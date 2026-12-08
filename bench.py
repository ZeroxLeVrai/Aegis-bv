#!/usr/bin/env python3
"""Aegis-bv V17 — Harnais de benchmark du moteur (mesure les gains Aegis-Titan).

    python bench.py                 # specs ci_smoke, budget 40M, threads auto
    python bench.py --quick         # budget 5M
    python bench.py --compare /chemin/v15_engine   # compare à un ancien binaire
    python bench.py --json bench_results.json

Chaque FOUND est re-vérifié intégralement égal à la spec sur les 176 lanes
+ 200 points aléatoires (contrat de sonorité). Imprime un tableau temps/coût.
"""

import argparse
import json
import os
import random
import shutil
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "v13"))

from ir import base_tests, parse_spec_ir, prog_on_tests  # noqa: E402
import engine  # noqa: E402

SPECS = [
    ("mul73", "mul:0,4", [0, 1, 3, 73], 1, 4, None),
    ("mul45", "mul:0,6", [0, 1, 2, 3, 5, 45], 1, 4, None),
    ("isolate", "sub:0,2;and:0,3;xor:0,4", [0, 1], 1, 2, None),
    ("rot_hash", "shl:0,3;lshr:0,4;or:6,7;add:0,5;xor:8,9",
     [0, 1, 7, 57, 11400714819323198485], 1, 3, None),
    ("abs", "lshr:0,3;icmpeq:4,2;sub:1,0;select:5,6,0", [0, 1, 63], 1, 3, None),
    ("byte_mask", "add:0,2;and:4,3", [0, 1, 255], 1, 3, 0xFF),
    ("avg_floor", "and:0,1;xor:0,1;lshr:5,3;add:4,6", [0, 1], 2, 4, None),
]


def full_tests(n):
    tests = list(base_tests(n)) + [(0, 0)] * 160
    rng = random.Random(1234)
    for _ in range(200):
        tests.append((rng.getrandbits(64),
                      rng.getrandbits(64) if n == 2 else 0))
    return tests


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--quick", action="store_true")
    ap.add_argument("--compare", default=None, help="binaire V15 de référence")
    ap.add_argument("--threads", type=int, default=None)
    ap.add_argument("--json", default=None)
    args = ap.parse_args()
    if shutil.which("rustc") is None:
        print("rustc absent — benchmark moteur indisponible")
        return 0
    budget = 5_000_000 if args.quick else 40_000_000
    engine.compile_engine()
    print(f"{'cible':12s} {'statut':32s} {'coût':>4s} {'temps':>8s}  égal176")
    print("-" * 72)
    total = 0.0
    rows = []
    for name, spec_text, consts, n, mc, dem in SPECS:
        spec = parse_spec_ir(spec_text)
        t0 = time.time()
        prog, cost, status = engine.run_engine(
            spec, consts, n, max_cost=mc, node_budget=budget,
            threads=args.threads, demanded=dem)
        dt = time.time() - t0
        total += dt
        ok = "—"
        if prog is not None:
            tests = full_tests(n)
            ok = "OUI" if prog_on_tests(prog, consts, n, tests) == \
                prog_on_tests(spec, consts, n, tests) else "NON !!!"
        print(f"{name:12s} {status:32s} {str(cost):>4s} {dt:7.3f}s  {ok}")
        row = {"name": name, "status": status, "cost": cost,
               "seconds": round(dt, 3), "equal176": ok}
        if args.compare:
            t0 = time.time()
            p2, c2, s2 = engine.run_engine(
                spec, consts, n, max_cost=mc, node_budget=budget,
                threads=args.threads, demanded=dem, engine_bin=args.compare)
            dt2 = time.time() - t0
            gain = dt2 / dt if dt > 0 else 0.0
            print(f"{'  (V15)':12s} {s2:32s} {str(c2):>4s} {dt2:7.3f}s  "
                  f"gain x{gain:.1f}")
            row["ref_seconds"] = round(dt2, 3)
            row["gain"] = round(gain, 2)
        rows.append(row)
    print("-" * 72)
    print(f"total V17 : {total:.2f}s  (budget {budget:,}/worker)")
    if args.json:
        with open(args.json, "w", encoding="utf-8") as f:
            json.dump({"version": "aegis-bv-v17", "budget": budget,
                       "total_seconds": round(total, 3), "rows": rows}, f, indent=2)
        print(f"→ {args.json}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
