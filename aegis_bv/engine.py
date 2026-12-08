"""Aegis-bv V18 « Hyperion-Apex » — wrapper du moteur Rust.

A8 : l'empreinte de compilation inclut le hash de COMPILE_FLAGS — tout
changement de drapeaux (-O3, lto=fat, panic=abort…) déclenche une
recompilation propre au lieu de réutiliser un binaire périmé.

A1/A3/A5 exposés via `endgame=`, `two_waves=`, `granular=` (None = défaut
moteur). `demanded=`, `seen_bits=`, `threads=` conservés à l'identique.
Chemin rapide 64 bits ; les autres largeurs passent par e-graph + SMT.
"""

import hashlib
import os
import subprocess
import sys
import tempfile
import threading
import time

from ir import parse_spec_ir, prog_cost  # noqa: F401  (ré-export pratique)

V13_DIR = os.path.dirname(os.path.abspath(__file__))
ENGINE_RS = os.path.join(V13_DIR, "engine.rs")
BUILD_DIR = os.path.join(V13_DIR, ".build")
ENGINE_BIN = os.path.join(BUILD_DIR, "aegis_engine")

COMPILE_FLAGS = ["-C", "opt-level=3", "-C", "lto=fat", "-C", "codegen-units=1",
                 "-C", "target-cpu=native", "-C", "panic=abort"]

_COMPILE_LOCK = threading.Lock()


def _flags_fingerprint():
    """A8 : empreinte des drapeaux (ordre inclus, tel que passé à rustc)."""
    return hashlib.sha256("\x00".join(COMPILE_FLAGS).encode()).hexdigest()[:16]


def _src_fingerprint():
    with open(ENGINE_RS, "rb") as f:
        src = hashlib.sha256(f.read()).hexdigest()[:16]
    return src + "-" + _flags_fingerprint()


def compile_engine(force=False, rustc="rustc"):
    """Compile si nécessaire ; cache par empreinte (source + drapeaux).
    Thread-safe : double vérification sous verrou (course Rust ∥ SMT, A7)."""
    with _COMPILE_LOCK:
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
              f"({time.time() - t0:.1f}s, -O3+LTO fat, native, panic=abort)")
        return ENGINE_BIN


def run_engine(spec_prog, consts, n_inputs, max_cost, cexs=(),
               node_budget=120_000_000, retry_noseen=True, timeout=900,
               engine_bin=None, dedup="candidate_only", threads=None,
               demanded=None, seen_bits=None,
               endgame=None, two_waves=None, granular=None):
    """Lance la recherche. Retourne (prog | None, cost, status).

    demanded   : masque u64 (Demanded-Bits) ou None — garde sonore côté Rust.
    seen_bits  : taille de la table de dédup (0/None = adaptatif au budget).
    threads    : borne les workers Rust (anti-sur-souscription).
    endgame    : A1 tablebase coûts 1-2 (None = défaut moteur).
    two_waves  : A3 vague noyau 7 op puis 15 op (None = défaut moteur).
    granular   : A5 file de tâches depth 0+1 (None = défaut moteur).

    status ∈ {FOUND, EXHAUSTED_NO_CANDIDATE, EXHAUSTED_WITH_HEURISTIC_DEDUP,
              BUDGET_EXHAUSTED, TIMEOUT, INVALID_SPEC, RESOURCE_LIMIT, ERROR}.
    Le coût transmis est RECALCULÉ côté Python avant d'être retourné.
    """
    if engine_bin is None:
        engine_bin = compile_engine()
    args = [engine_bin,
            "--spec", ";".join(f"{p[0]}:{p[1]},{p[2]},{p[3]}" for p in spec_prog),
            "--n-inputs", str(n_inputs),
            "--consts", ",".join(str(c & ((1 << 64) - 1)) for c in consts),
            "--max-cost", str(max_cost),
            "--node-budget", str(node_budget),
            "--dedup", dedup]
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
        return (None, 0, status if status != "ERROR" else "INVALID_SPEC")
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
