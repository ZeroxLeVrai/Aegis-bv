"""Aegis-bv — wrapper du moteur Rust.

A8 : l'empreinte de compilation inclut le hash de COMPILE_FLAGS — tout
changement de drapeaux (-O3, lto=fat, panic=abort…) déclenche une
recompilation propre au lieu de réutiliser un binaire périmé.

A1/A3/A5 exposés via `endgame=`, `two_waves=`, `granular=` (None = défaut
moteur). `demanded=`, `seen_bits=`, `threads=` conservés à l'identique.
Chemin rapide 64 bits ; les autres largeurs passent par e-graph + SMT.
"""

import os
import subprocess
import sys
import threading
import time

from ir import parse_spec_ir, prog_cost  # noqa: F401  (ré-export pratique)

PKG_DIR = os.path.dirname(os.path.abspath(__file__))
ENGINE_RS = os.path.join(PKG_DIR, "engine.rs")
BUILD_DIR = os.path.join(PKG_DIR, ".build")
ENGINE_BIN = os.path.join(BUILD_DIR, "aegis_engine")

# 0.6.3 — flags de compilation adaptatifs. Par défaut : -O3+LTO fat et
# symbols strippés (optimisation et ciblage natif conservés, binaire beaucoup
# plus léger). En CI (AEGIS_FAST_COMPILE=1)
# ou sous qemu (AEGIS_EMULATED=1) : -O1 sans LTO — le binaire reste
# EXACTEMENT aussi correct (les flags n'affectent que la perf, jamais la
# sémantique), mais compile 3-5× plus vite (~6-10 s au lieu de ~30 s).
_FAST_COMPILE = (os.environ.get("AEGIS_FAST_COMPILE") == "1"
                 or os.environ.get("AEGIS_EMULATED") == "1")
COMPILE_FLAGS = (["-C", "opt-level=1", "-C", "panic=abort"]
                 if _FAST_COMPILE else
                 ["-C", "opt-level=3", "-C", "lto=fat", "-C", "codegen-units=1",
                  "-C", "target-cpu=native", "-C", "panic=abort", "-C", "strip=symbols"])

_COMPILE_LOCK = threading.Lock()


class _ProcessCompileLock:
    """0.6.1 — verrou de compilation INTER-processus (fcntl.flock).

    Avec --jobs auto (ProcessPoolExecutor), chaque worker est un
    processus séparé avec son propre threading.Lock : sans verrou
    inter-processus, N workers compilent le moteur Rust EN PARALLÈLE
    (~30 s gaspillés chacun en CI). Ce verrou fichier sérialise la
    compilation : le premier worker compile, les autres voient le
    stamp et réutilisent le binaire. Fail-soft : si fcntl est
    indisponible (Windows), repli sur le verrou threading seul."""

    def __init__(self):
        self._fd = None
        self._f = None

    def __enter__(self):
        os.makedirs(BUILD_DIR, exist_ok=True)
        try:
            import fcntl
            self._f = open(os.path.join(BUILD_DIR, ".compile.lock"), "a+")
            fcntl.flock(self._f.fileno(), fcntl.LOCK_EX)
        except (ImportError, OSError):
            self._f = None
        return self

    def __exit__(self, *exc):
        if self._f is not None:
            try:
                import fcntl
                fcntl.flock(self._f.fileno(), fcntl.LOCK_UN)
                self._f.close()
            except (ImportError, OSError):
                pass
        return False


def _flags_fingerprint():
    """A8 : empreinte des drapeaux (ordre inclus, tel que passé à rustc)."""
    import hashlib
    return hashlib.sha256("\x00".join(COMPILE_FLAGS).encode()).hexdigest()[:16]


def _src_fingerprint():
    # V21.2b : hacher TOUS les .rs du paquet (kb_ext.rs / engine_word.rs sont
    # include!-és par engine.rs — un include! modifié DOIT recompiler).
    import hashlib
    h = hashlib.sha256()
    for name in sorted(os.listdir(PKG_DIR)):
        if name.endswith(".rs"):
            with open(os.path.join(PKG_DIR, name), "rb") as f:
                h.update(name.encode())
                h.update(b"\x00")
                h.update(f.read())
    src = h.hexdigest()[:16]
    return src + "-" + _flags_fingerprint()


def compile_engine(force=False, rustc="rustc"):
    """Compile si nécessaire ; cache par empreinte (source + drapeaux).
    Thread-safe ET process-safe : double vérification sous verrou
    threading (course Rust ∥ SMT, A7) ET verrou fichier fcntl
    (ProcessPoolExecutor --jobs auto, 0.6.1) — un seul worker compile,
    les autres réutilisent le binaire via le stamp."""
    with _COMPILE_LOCK, _ProcessCompileLock():
        os.makedirs(BUILD_DIR, exist_ok=True)
        fp = _src_fingerprint()
        stamp = os.path.join(BUILD_DIR, "engine.stamp")
        if not force and os.path.exists(ENGINE_BIN) and os.path.exists(stamp):
            with open(stamp) as f:
                if f.read().strip() == fp:
                    return ENGINE_BIN
        t0 = time.time()
        # P1-E : compilation atomique — un échec rustc ne tronque ni le
        # binaire existant ni le stamp ; os.replace() uniquement après succès.
        import tempfile
        fd, tmp_bin = tempfile.mkstemp(prefix="aegis_engine.", dir=BUILD_DIR)
        os.close(fd)
        os.remove(tmp_bin)
        tmp_stamp = None
        try:
            r = subprocess.run([rustc, *COMPILE_FLAGS, "-o", tmp_bin, ENGINE_RS],
                               capture_output=True, text=True, timeout=900)
            if r.returncode != 0:
                raise RuntimeError("Compilation du moteur Aegis-bv échouée :\n"
                                   + r.stderr[-3000:])
            os.replace(tmp_bin, ENGINE_BIN)
            fd2, tmp_stamp = tempfile.mkstemp(prefix="engine.stamp.", dir=BUILD_DIR)
            with os.fdopen(fd2, "w") as f:
                f.write(fp)
                f.flush()
                os.fsync(f.fileno())
            os.replace(tmp_stamp, stamp)
            tmp_stamp = None
        finally:
            for leftover in (tmp_bin, tmp_stamp):
                if leftover and os.path.exists(leftover):
                    try:
                        os.remove(leftover)
                    except OSError:
                        pass
        print(f"  ▸ Moteur Rust Aegis-bv compilé "
              f"({time.time() - t0:.1f}s, {' '.join(COMPILE_FLAGS)})")
        return ENGINE_BIN


def run_engine(spec_prog, consts, n_inputs, max_cost, cexs=(),
               node_budget=120_000_000, retry_noseen=True, timeout=900,
               engine_bin=None, dedup="candidate_only", threads=None,
               demanded=None, seen_bits=None,
               endgame=None, two_waves=None, granular=None, width=None):
    """Lance la recherche. Retourne (prog | None, cost, status).

    demanded   : masque u64 (Demanded-Bits) ou None — garde sonore côté Rust.
    seen_bits  : taille de la table de dédup (None = borne RAM + budget).
    threads    : borne les workers Rust (défaut auto du moteur).
    endgame    : A1 tablebase coûts 1-2 (None = défaut moteur).
    two_waves  : A3 vague noyau 7 op puis 15 op (None = défaut moteur).
    granular   : A5 file de tâches depth 0+1 (None = défaut moteur).

    status ∈ {FOUND, EXHAUSTED_NO_CANDIDATE, EXHAUSTED_WITH_HEURISTIC_DEDUP,
              BUDGET_EXHAUSTED, TIMEOUT, INVALID_SPEC, RESOURCE_LIMIT, ERROR}.
    Le coût transmis est RECALCULÉ côté Python avant d'être retourné.
    """
    # 0.6.2 — le moteur Rust suppose n_inputs ≤ 2 (tests en paires, CEX en
    # paires) : au-delà, refuser PROPREMENT ici (INVALID_SPEC → l'étage Rust
    # est ignoré en fail-soft, repli sur les étages Python/SMT/Lean) au lieu
    # de planter sur le unpacking des CEX ou de panicper côté Rust.
    if n_inputs > 2:
        return (None, 0, "INVALID_SPEC")
    if seen_bits is None:
        from resources import resolve_resource_plan
        plan = resolve_resource_plan("eco")
        need = max(0, int(node_budget)) * 2
        budget_bits = max(10, (need - 1).bit_length()) if need else 10
        seen_bits = min(plan["seen_bits"], budget_bits)
    if engine_bin is None:
        engine_bin = compile_engine()
    args = [engine_bin,
            "--spec", ";".join(f"{p[0]}:{p[1]},{p[2]},{p[3]}" for p in spec_prog),
            "--n-inputs", str(n_inputs),
            "--consts", ",".join(str(c & ((1 << 64) - 1)) for c in consts),
            "--max-cost", str(max_cost),
            "--node-budget", str(node_budget),
            "--dedup", dedup]
    # V21.2b : chemin multi-largeur (8/16/32/128) — dispatch côté moteur.
    if width is not None and width != 64:
        args += ["--width", str(width)]
    if threads is not None:
        args += ["--threads", str(threads)]
    if demanded is not None:
        args += ["--demanded", f"0x{demanded & ((1 << 64) - 1):x}"]
    if seen_bits is not None:
        args += ["--seen-bits", str(seen_bits)]
    if endgame is not None:
        args += ["--tablebase", "1" if endgame else "0"]
    if two_waves is not None:
        args += ["--waves", "1" if two_waves else "0"]
    if granular is not None:
        args += ["--pairs", "1" if granular else "0"]
    if retry_noseen:
        args.append("--retry-noseen")
    for (cx, cy) in cexs:
        args += ["--cex", f"0x{cx & ((1 << 64) - 1):x}:0x{cy & ((1 << 64) - 1):x}"]
    try:
        r = subprocess.run(args, capture_output=True, text=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        return (None, 0, "TIMEOUT")
    status = "ERROR"
    for line in (r.stdout or "").splitlines():
        if line.startswith("STATUS "):
            status = line[7:].strip()
    if r.returncode != 0:
        return (None, 0, status)
    prog, cost, length = None, None, None
    for line in r.stdout.splitlines():
        parts = line.split()
        if len(parts) >= 5 and parts[0] == "IR":
            try:
                inst = (parts[1], int(parts[2]), int(parts[3]), int(parts[4]), 0)
            except ValueError:
                continue
            prog = (prog or []) + [inst]
        elif line.startswith("COST "):
            try:
                cost = int(line[5:].strip())
            except ValueError:
                cost = None
        elif line.startswith("LENGTH "):
            try:
                length = int(line[7:].strip())
            except ValueError:
                length = None
    if prog is None:
        return (None, 0, status)
    if length is not None and len(prog) != length:
        return (None, 0, "ERROR")
    actual = prog_cost(prog)
    if cost is not None and actual != cost:
        return (None, 0, "ERROR")
    return (prog, actual, status if status != "ERROR" else "FOUND")


def run_const_mul(target, width=64, max_ops=4, node_budget=2_000_000,
                  timeout=60, engine_bin=None):
    """V21.1 — BFS const-mul natif. Retourne (chain | None, status).

    chain = tuple d'étapes ("add"|"sub"|"shl", vi, vj, a), format IDENTIQUE
    à const_mul._shortest_chain. Fail-closed : toute sortie incohérente →
    (None, "ERROR") ; l'appelant retombe alors sur le BFS Python pur.
    """
    if width not in (8, 16, 32, 64):
        return (None, "INVALID_SPEC")
    if engine_bin is None:
        engine_bin = compile_engine()
    m = (1 << width) - 1
    args = [engine_bin, "--const-mul",
            "--target", str(target & m),
            "--width", str(width),
            "--max-ops", str(max_ops),
            "--node-budget", str(node_budget)]
    try:
        r = subprocess.run(args, capture_output=True, text=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        return (None, "TIMEOUT")
    except OSError:
        return (None, "ERROR")
    status = "ERROR"
    steps = []
    length = None
    for line in (r.stdout or "").splitlines():
        parts = line.split()
        if line.startswith("STATUS "):
            status = line[7:].strip()
        elif len(parts) == 5 and parts[0] == "CM_STEP":
            if parts[1] not in ("add", "sub", "shl"):
                return (None, "ERROR")
            try:
                vi, vj, a = int(parts[2]), int(parts[3]), int(parts[4])
            except ValueError:
                return (None, "ERROR")
            steps.append((parts[1], vi, vj, a))
        elif line.startswith("CM_LEN "):
            try:
                length = int(line[7:].strip())
            except ValueError:
                length = None
    if r.returncode != 0:
        return (None, status if status != "ERROR" else "ERROR")
    if status != "FOUND":
        return (None, status)
    if not steps or (length is not None and len(steps) != length):
        return (None, "ERROR")
    if len(steps) > max_ops:
        return (None, "ERROR")
    return (tuple(steps), "FOUND")


def main(argv):
    spec_text = argv[1] if len(argv) > 1 else "sub:0,2;and:0,3;xor:0,4"
    n_inputs = int(argv[2]) if len(argv) > 2 else 1
    consts = [int(c) for c in argv[3].split(",")] if len(argv) > 3 else [0, 1]
    max_cost = int(argv[4]) if len(argv) > 4 else 4
    spec = parse_spec_ir(spec_text)
    compile_engine()
    t0 = time.time()
    prog, cost, status = run_engine(spec, consts, n_inputs, max_cost)
    dt = time.time() - t0
    if prog is None:
        print(f"aucun candidat [{status}] ({dt:.1f}s)")
        return 1
    print(f"coût {cost} [{status}] ({dt:.1f}s)")
    for p in prog:
        print(f"  {p[0]} {p[1]} {p[2]} {p[3]}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
