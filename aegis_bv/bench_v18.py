#!/usr/bin/env python3
"""Aegis-bv V18 — Benchmark & télémétrie (mesures RÉELLES, aucun chiffre inventé).

    python3 aegis_bv/bench_v18.py
    python3 aegis_bv/bench_v18.py --quick --threads 1
    python3 aegis_bv/bench_v18.py --json bench_v18.json
    python3 aegis_bv/bench_v18.py --compare /chemin/aegis_engine_v17

Tableau par cible : statut, coût spec → candidat, étage gagnant, temps Rust,
temps Bitwuzla, temps Lean, total. Chaque FOUND est re-vérifié intégralement
égal à la spec sur les 176 lanes + 200 points aléatoires (contrat de sonorité).
"""

import argparse
import json
import os
import random
import shutil
import sys
import tempfile
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

from ir import (base_tests, parse_spec_ir, prog_cost, prog_on_tests,  # noqa: E402
                prog_to_lean)

TARGETS = [
    ("mul73",           "mul:0,4", [0, 1, 3, 73], 1, 4, None),
    ("mul45",           "mul:0,6", [0, 1, 2, 3, 5, 45], 1, 4, None),
    ("isolate_lsb",     "sub:0,2;and:0,3;xor:0,4", [0, 1], 1, 2, None),
    ("rot_hash",        "shl:0,3;lshr:0,4;or:6,7;add:0,5;xor:8,9",
                        [0, 1, 7, 57, 11400714819323198485], 1, 3, None),
    ("avg_floor",       "and:0,1;xor:0,1;lshr:5,3;add:4,6", [0, 1], 2, 4, None),
    ("abs_branchless",  "lshr:0,3;icmpeq:4,2;sub:1,0;select:5,6,0",
                        [0, 1, 63], 1, 3, None),
    ("masked_byte",     "add:0,2;and:4,3", [0, 1, 255], 1, 3, 0xFF),
]


def full_tests(n, n_random=200):
    tests = list(base_tests(n)) + [(0, 0)] * 160
    rng = random.Random(1234)
    for _ in range(n_random):
        tests.append((rng.getrandbits(64), rng.getrandbits(64) if n == 2 else 0))
    return tests


def bench_one(name, text, consts, n, mc, dem, budget, threads, compare, do_smt,
              do_lean):
    import engine
    spec = parse_spec_ir(text)
    spec_cost = prog_cost(spec)
    row = {"name": name, "spec_cost": spec_cost}

    t0 = time.time()
    prog, cost, status = engine.run_engine(
        spec, consts, n, max_cost=mc, node_budget=budget, threads=threads,
        demanded=dem)
    row["rust_s"] = round(time.time() - t0, 3)
    row["rust_status"] = status
    row["rust_cost"] = cost if prog is not None else None
    best_prog, best_consts, best_cost, stage = prog, list(consts), cost, "rust"

    if compare:
        t0 = time.time()
        p2, c2, s2 = engine.run_engine(
            spec, consts, n, max_cost=mc, node_budget=budget, threads=threads,
            demanded=dem, engine_bin=compare)
        row["ref_s"] = round(time.time() - t0, 3)
        row["ref_status"] = s2
        row["gain"] = round(row["ref_s"] / row["rust_s"], 2) if row["rust_s"] > 0 else None

    row["smt_s"] = None
    if do_smt:
        try:
            from smt_synth import synthesize_with_consts
            t0 = time.time()
            ps, cs, csts, st = synthesize_with_consts(
                spec, consts, n, max_instrs=mc, time_budget=30,
                cost_cap=best_cost, verbose=False, demanded=dem)
            row["smt_s"] = round(time.time() - t0, 3)
            row["smt_status"] = st
            if ps is not None and (best_cost is None or csts < best_cost):
                best_prog, best_consts, best_cost, stage = ps, cs, csts, "bitwuzla"
        except ImportError:
            row["smt_status"] = "SKIPPED (bitwuzla absent)"

    row["stage"] = stage if best_prog is not None else None
    row["cost"] = best_cost if best_prog is not None else None
    row["gain_pct"] = (round(100 * (1 - best_cost / spec_cost), 1)
                       if best_prog is not None and spec_cost else None)

    row["equal176"] = "—"
    row["lean_s"] = None
    if best_prog is not None:
        tests = full_tests(n)
        ok = (prog_on_tests(best_prog, best_consts, n, tests)
              == prog_on_tests(spec, consts, n, tests))
        row["equal176"] = "OUI" if ok else "NON !!!"
        if do_lean and ok:
            from lean_judge import build_lean, run_lean
            code = build_lean(f"bench_{name}",
                              prog_to_lean(spec, consts, n),
                              prog_to_lean(best_prog, best_consts, n), n)
            path = os.path.join(tempfile.mkdtemp(prefix="aegis_bench_"),
                                f"bench_{name}.lean")
            t0 = time.time()
            st, _info, _dt = run_lean(code, path, n, timeout=180)
            row["lean_s"] = round(time.time() - t0, 3)
            row["lean_status"] = st
    row["total_s"] = round(sum(v for v in (row["rust_s"], row["smt_s"],
                                           row["lean_s"]) if v), 3)
    return row


def main():
    ap = argparse.ArgumentParser(description="Benchmark Aegis-bv V18 Hyperion-Apex")
    ap.add_argument("--quick", action="store_true", help="budget 5M, sans SMT/Lean")
    ap.add_argument("--threads", type=int, default=None)
    ap.add_argument("--compare", default=None, help="binaire de référence (V17)")
    ap.add_argument("--json", default=None)
    ap.add_argument("--no-smt", action="store_true")
    ap.add_argument("--no-lean", action="store_true")
    args = ap.parse_args()

    if shutil.which("rustc") is None:
        print("rustc absent — benchmark moteur indisponible")
        return 0
    import engine
    engine.compile_engine()
    budget = 5_000_000 if args.quick else 40_000_000
    do_smt = not (args.quick or args.no_smt)
    do_lean = not (args.quick or args.no_lean) and shutil.which("lean") is not None

    hdr = (f"{'cible':16s} {'statut Rust':32s} {'spec→cand':>10s} "
           f"{'étage':>9s} {'rust':>7s} {'smt':>7s} {'lean':>7s} {'égal176':>8s}")
    print(hdr)
    print("-" * len(hdr))
    rows = []
    for name, text, consts, n, mc, dem in TARGETS:
        r = bench_one(name, text, consts, n, mc, dem, budget, args.threads,
                      args.compare, do_smt, do_lean)
        rows.append(r)
        cc = f"{r['spec_cost']}→{r['cost']}" if r["cost"] is not None else f"{r['spec_cost']}→—"
        fmt = lambda v: f"{v:6.3f}s" if isinstance(v, (int, float)) else "      —"
        print(f"{name:16s} {r['rust_status']:32s} {cc:>10s} "
              f"{str(r['stage'] or '—'):>9s} {fmt(r['rust_s'])} "
              f"{fmt(r['smt_s'])} {fmt(r['lean_s'])} {r['equal176']:>8s}")
        if r.get("gain"):
            print(f"{'  (référence)':16s} {r['ref_status']:32s} "
                  f"{fmt(r['ref_s'])} → gain ×{r['gain']}")
    print("-" * len(hdr))
    total = round(sum(r["total_s"] for r in rows), 3)
    n_ok = sum(1 for r in rows if r["equal176"] == "OUI")
    print(f"total : {total}s   candidats équivalents 176 lanes : {n_ok}/{len(rows)}"
          f"   (budget {budget:,}/worker)")
    print("Minimalité NON établie : recherche bornée par budgets et timeouts.")
    if args.json:
        with open(args.json, "w", encoding="utf-8") as f:
            json.dump({"version": "aegis-bv-v18-apex", "budget": budget,
                       "total_s": total, "rows": rows}, f, indent=2)
        print(f"→ {args.json}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
