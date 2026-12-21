"""0.4.5 roadmap 4 — serveur Lean 4 persistant en RAM (protocole LSP stdio).

Au lieu de relancer le binaire `lean` à chaque preuve (rechargement de la
bibliothèque standard à chaque fois : 4–7 s), un seul processus
`lean --server` reste chaud en mémoire ; chaque nouveau fichier passe de
~6 s à quelques dizaines de millisecondes.

Protocole : JSON-RPC / LSP sur stdio (framing Content-Length). Cycle par
fichier : textDocument/didOpen → collecte des publishDiagnostics →
détection de QUIESCENCE (plus aucun message pendant QUIESCE_S après le
premier diagnostic, borne globale = timeout demandé).

Mapping diagnostics (identique au chemin subprocess de lean_judge) :
  * severity 1 (erreur) → FAIL ;
  * « declaration uses 'sorry' » / « sorryAx » → FAIL (jamais un OK) ;
  * « depends on axioms » / « does not depend on any axioms » → audit de
    la liste blanche (lean_judge.audit_axioms) ;
  * « deterministic timeout » / « maxHeartbeats » → TIMEOUT ;
  * rien → OK.

FAIL-SOFT TOTAL : toute exception, timeout ou sortie du serveur est
convertie en ServerUnavailable — l'appelant (lean_judge.run_lean) retombe
alors sur le chemin subprocess historique, sans jamais affaiblir le TCB.
Désactivable via AEGIS_LEAN_SERVER=0.
"""
import json
import os
import atexit
import queue
import shutil
import signal
import subprocess
import threading
import time

QUIESCE_S = 0.4
INIT_TIMEOUT_S = 30


class ServerUnavailable(Exception):
    """Le serveur Lean n'est pas utilisable → repli subprocess."""


def _content_length_framing(obj):
    body = json.dumps(obj).encode("utf-8")
    return b"Content-Length: " + str(len(body)).encode("ascii") + \
        b"\r\n\r\n" + body


class LeanServer:
    """Client LSP minimal pour `lean --server` (stdio). Mono-thread par
    verrou ; un thread lecteur alimente une file de messages."""

    def __init__(self):
        self.proc = None
        self.lock = threading.Lock()
        self.msgs = queue.Queue()
        self.reader = None
        self._next_id = 1
        self._process_group = False

    def _start(self):
        lean = shutil.which("lean")
        if not lean:
            raise ServerUnavailable("lean introuvable (PATH ?)")
        from lean_judge import _repo_lean_env
        self.proc = subprocess.Popen(
            [lean, "--server"], stdin=subprocess.PIPE,
            stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
            env={**os.environ, **_repo_lean_env()},
            start_new_session=os.name == "posix")
        self._process_group = os.name == "posix"
        self.reader = threading.Thread(target=self._read_loop, daemon=True)
        self.reader.start()
        self._initialize()

    def _read_loop(self):
        f = self.proc.stdout
        try:
            while True:
                headers = {}
                line = f.readline()
                if not line:
                    break
                if line in (b"\r\n", b"\n"):
                    continue
                while line not in (b"\r\n", b"\n", b""):
                    k, _sep, v = line.decode("ascii", "replace").partition(":")
                    headers[k.strip().lower()] = v.strip()
                    line = f.readline()
                n = int(headers.get("content-length", "0"))
                if n <= 0:
                    continue
                body = f.read(n)
                try:
                    self.msgs.put(json.loads(body.decode("utf-8")))
                except ValueError:
                    continue
        except Exception:
            pass

    def _send(self, obj):
        try:
            self.proc.stdin.write(_content_length_framing(obj))
            self.proc.stdin.flush()
        except Exception as e:
            raise ServerUnavailable(f"envoi LSP impossible : {e}")

    def _initialize(self):
        rid = self._next_id
        self._next_id += 1
        self._send({"jsonrpc": "2.0", "id": rid, "method": "initialize",
                    "params": {"processId": os.getpid(),
                               "rootUri": "file://" + os.getcwd(),
                               "capabilities": {}}})
        deadline = time.time() + INIT_TIMEOUT_S
        while time.time() < deadline:
            try:
                m = self.msgs.get(timeout=0.1)
            except queue.Empty:
                continue
            if m.get("id") == rid:
                break
        self._send({"jsonrpc": "2.0", "method": "initialized",
                    "params": {}})

    def _drain(self, deadline, uri):
        """Collecte les publishDiagnostics jusqu'à quiescence ou deadline.

        Sémantique LSP : chaque publication REMPLACE le jeu de diagnostics
        de l'URI (le serveur re-publie l'état complet à chaque snapshot
        d'élaboration). On ne garde donc que la DERNIÈRE publication —
        accumuler concaténerait des états obsolètes (faux FAIL)."""
        last_activity = time.time()
        diags = []
        got_diag = False
        while time.time() < deadline:
            try:
                m = self.msgs.get(timeout=0.05)
            except queue.Empty:
                if got_diag and time.time() - last_activity >= QUIESCE_S:
                    break
                continue
            last_activity = time.time()
            if m.get("method") == "textDocument/publishDiagnostics":
                p = m.get("params") or {}
                if p.get("uri") == uri:
                    diags = list(p.get("diagnostics") or [])
                    if diags:
                        got_diag = True
            elif m.get("method") == "$/lean/fileProgress":
                p = m.get("params") or {}
                text_document = p.get("textDocument") or {}
                if text_document.get("uri") == uri and \
                        "processing" in p and not p["processing"]:
                    return diags
        return diags

    def _did_close(self, uri):
        try:
            self._send({"jsonrpc": "2.0", "method": "textDocument/didClose",
                        "params": {"textDocument": {"uri": uri}}})
        except Exception:
            pass

    def run_code(self, code, path, timeout):
        """Retourne (status, info, dt) — lève ServerUnavailable en cas de
        souci de transport (l'appelant retombe alors sur subprocess)."""
        with self.lock:
            if self.proc is None or self.proc.poll() is not None:
                self._start()
            t0 = time.time()
            uri = "file://" + os.path.abspath(path)
            with open(path, "w", encoding="utf-8") as f:
                f.write(code)
            lang_id = "lean4"
            self._send({"jsonrpc": "2.0", "method":
                        "textDocument/didOpen",
                        "params": {"textDocument": {"uri": uri,
                                                    "languageId": lang_id,
                                                    "version": 1,
                                                    "text": code}}})
            diags = self._drain(time.time() + timeout, uri)
            dt = time.time() - t0
            status, info = _diagnostics_status(diags)
            if status is None:
                raise ServerUnavailable("aucun diagnostic exploitable")
            self._did_close(uri)
            return status, info, dt

    def shutdown(self):
        with self.lock:
            if self.proc is None:
                return
            proc = self.proc
            try:
                if proc.poll() is None:
                    rid = self._next_id
                    self._next_id += 1
                    self._send({"jsonrpc": "2.0", "id": rid,
                                "method": "shutdown", "params": None})
                    deadline = time.time() + 5
                    while time.time() < deadline:
                        try:
                            message = self.msgs.get(timeout=0.1)
                        except queue.Empty:
                            continue
                        if message.get("id") == rid:
                            break
                    self._send({"jsonrpc": "2.0", "method": "exit"})
            except Exception:
                pass
            try:
                proc.wait(timeout=5)
            except Exception:
                try:
                    if self._process_group and os.name == "posix":
                        os.killpg(proc.pid, signal.SIGKILL)
                    else:
                        proc.kill()
                except Exception:
                    try:
                        proc.kill()
                    except Exception:
                        pass
                try:
                    proc.wait(timeout=5)
                except Exception:
                    pass
            self._process_group = False
            for pipe in (proc.stdin, proc.stdout):
                try:
                    if pipe is not None:
                        pipe.close()
                except Exception:
                    pass
            self.proc = None


_SERVER = None


def _get_server():
    global _SERVER
    if _SERVER is None:
        _SERVER = LeanServer()
    return _SERVER


def run_via_server(code, path, arity, timeout):
    """(status, info, dt) via le serveur persistant, ou None si le serveur
    n'est pas disponible (l'appelant retombe sur subprocess). Aucune
    exception ne s'échappe : fail-soft total."""
    if os.environ.get("AEGIS_LEAN_SERVER", "1") == "0":
        return None
    if shutil.which("lean") is None:
        return None
    try:
        srv = _get_server()
        res = srv.run_code(code, path, timeout)
        if _SERVER is not None and _SERVER not in _atexit_registered:
            atexit.register(_SERVER.shutdown)
            _atexit_registered.add(_SERVER)
        return res
    except Exception:
        try:
            if _SERVER is not None:
                _SERVER.shutdown()
        except Exception:
            pass
        return None


_atexit_registered = set()


def _diagnostics_status(diags):
    """Mappe les diagnostics LSP → (status, info) du juge. Retourne
    (None, None) si aucun diagnostic exploitable."""
    if not diags:
        return None, None
    out_parts = []
    has_error = False
    has_sorry = False
    has_timeout = False
    axioms_lines = []
    for d in diags:
        msg = str(d.get("message", ""))
        sev = d.get("severity")
        out_parts.append(msg)
        low = msg.lower()
        if "declaration uses 'sorry'" in msg or "sorryAx" in msg:
            has_sorry = True
        if "deterministic timeout" in low or "maxheartbeats" in low:
            has_timeout = True
        if "depends on axioms" in msg or \
                "does not depend on any axioms" in msg:
            axioms_lines.append(msg)
        if sev == 1:
            has_error = True
    out = "\n".join(out_parts)
    if has_sorry:
        return "FAIL", "sorry détecté dans la sortie Lean : " + out[-500:]
    if has_timeout:
        return "TIMEOUT", out[-500:]
    if has_error:
        return "FAIL", out[-3500:]
    if axioms_lines:
        from lean_judge import audit_axioms
        ok, bad = audit_axioms("\n".join(axioms_lines))
        if not ok:
            return "FAIL", "audit axiomes : " + str(bad)[:300]
        return "OK", out
    return None, None
