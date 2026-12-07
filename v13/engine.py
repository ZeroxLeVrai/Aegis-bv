"""V13 — Moteur Rust générique : wrapper subprocess.

Le binaire est compilé UNE fois (agnostique : la spec IR passe par CLI).
Aucune fonction codée en dur : `run_engine` résout n'importe quelle
fonction décrite par un programme IR.

Références :
- google/souper : superoptimiseur piloté par une spec LLVM, moteur de
  recherche séparé de la spécification (même découplage ici).
- Hacker's Delight : idiomes bit-tricks découverts par énumération.
"""

import hashlib
import os
import subprocess
import sys
import time

from ir import parse_spec_ir, prog_cost  # noqa: F401  (ré-export pratique)

V13_DIR = os.path.dirname(os.path.abspath(__file__))
ENGINE_RS = os.path.join(V13_DIR, "engine.rs")
BUILD_DIR = os.path.join(V13_DIR, ".build")
ENGINE_BIN = os.path.join(BUILD_DIR, "v13_engine")

import threading

COMPILE_FLAGS = ["-C", "opt-level=3", "-C", "codegen-units=1", "-C", "target-cpu=native"]

_COMPILE_LOCK = threading.Lock()


def _src_fingerprint():
    with open(ENGINE_RS, "rb") as f:
        return hashlib.sha256(f.read()).hexdigest()[:16]


def compile_engine(force=False, rustc="rustc"):
    """Compile le moteur si nécessaire (cache par empreinte du source Rust).
    Thread-safe : double vérification sous verrou (le pipeline parallélise
    les cibles, jamais deux rustc concurrents sur la même sortie)."""
    with _COMPILE_LOCK:
        os.makedirs(BUILD_DIR, exist_ok=True)
        fp = _src_fingerprint()
        stamp = os.path.join(BUILD_DIR, "engine.stamp")
        if not force and os.path.exists(ENGINE_BIN) and os.path.exists(stamp):
            with open(stamp) as f:
                if f.read().strip() == fp:
                    return ENGINE_BIN
        t0 = time.time()
        r = subprocess.run([rustc, *COMPILE_FLAGS, "-o", ENGINE_BIN, ENGINE_RS],
                           capture_output=True, text=True, timeout=600)
        if r.returncode != 0:
            raise RuntimeError("Compilation du moteur V13 échouée :\n" + r.stderr[-3000:])
        with open(stamp, "w") as f:
            f.write(fp)
        print(f"  ▸ Moteur Rust V13 compilé ({time.time() - t0:.1f}s, -O3, target-cpu=native)")
        return ENGINE_BIN


def run_engine(spec_prog, consts, n_inputs, max_cost, cexs=(),
               node_budget=120_000_000, retry_noseen=True, timeout=900,
               engine_bin=None, dedup="candidate_only", threads=None):
    """Lance la recherche. Retourne (prog | None, cost, status).

    spec_prog : programme IR (5-tuples) — la cible est évaluée côté Rust.
    cexs      : contre-exemples CEGIS [(x, y), ...] à injecter dans les tests.
    dedup     : "candidate_only" (dédup heuristique par valeur) ou
                "prove_minimality" (dédup désactivé — pruning sain).
    threads   : borne le nombre de workers Rust internes (utile quand
                l'appelant parallélise déjà lui-même — jamais 5 x CPU).

    status ∈ {FOUND, EXHAUSTED_NO_CANDIDATE, EXHAUSTED_WITH_HEURISTIC_DEDUP,
              BUDGET_EXHAUSTED, TIMEOUT, INVALID_SPEC, RESOURCE_LIMIT, ERROR}.
    Aucune confusion : "aucun candidat" sous dédup heuristique n'est jamais
    rapporté comme une exhaustion prouvée, et le coût transmis par le
    binaire est RECALCULÉ côté Python (prog_cost) avant d'être retourné.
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
    # Validation stricte (V13.2) : longueur == LENGTH annoncé, coût IR
    # recalculé == COST annoncé. Une incohérence n'est jamais retournée.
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
