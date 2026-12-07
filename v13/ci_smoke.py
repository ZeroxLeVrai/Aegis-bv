"""V13 — CI smoke : découverte FROM SCRATCH (cache neuf) sur fonctions inédites,
certifiées en Lean 4 bv_decide dans UNE suite Optimized.lean.

Gate : chaque cible doit être PROUVED avec un coût STRICTEMENT inférieur à la
spec, la suite complète doit compiler et passer l'audit d'axiomes.
Aucun raccourci codé en dur : tout passe par pipeline.optimize (e-graph +
moteur Rust + synthèse SMT + 3 oracles).
"""

import json
import os
import sys
import tempfile
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

from ir import parse_spec_ir, prog_cost, prog_to_lean   # noqa: E402
from lean_judge import build_suite, run_lean        # noqa: E402
from pipeline import optimize                       # noqa: E402
import cache                                        # noqa: E402

# Cibles inédites : (nom, spec IR, constantes, arité, coût attendu max)
TARGETS = [
    ("v13_mul73",      "mul:0,4",                       [0, 1, 3, 73],       1, 4),
    ("v13_isolate",    "sub:0,2;and:0,3;xor:0,4",       [0, 1],              1, 2),
    ("v13_rot_hash",   "shl:0,3;lshr:0,4;or:6,7;add:0,5;xor:8,9",
                       [0, 1, 7, 57, 11400714819323198485], 1, 3),
    ("v13_abs",        "lshr:0,3;icmpeq:4,2;sub:1,0;select:5,6,0", [0, 1, 63], 1, 3),
    ("v13_mul45",      "mul:0,6",                       [0, 1, 2, 3, 5, 45], 1, 4),
]

SMOKE_DIR = tempfile.mkdtemp(prefix="v13_smoke_")
SUITE = os.path.join(SMOKE_DIR, "Optimized.lean")


def main():
    t0 = time.time()
    cache.clear()
    os.environ["V13_CACHE"] = os.path.join(tempfile.mkdtemp(prefix="v13_cache_"),
                                           "verified_cache.json")
    print("═" * 70)
    print(" V13 SMOKE — découverte from scratch (cache neuf), juge Lean 4")
    print("═" * 70)

    results = []
    for name, spec_text, consts, arity, expect_cost in TARGETS:
        spec = parse_spec_ir(spec_text)
        print(f"\n▸ {name}  (coût spec = {prog_cost(spec)})")
        res = optimize(spec, consts, arity, name=name, max_cost=expect_cost,
                       smt_instrs=expect_cost, node_budget=40_000_000,
                       engine_timeout=420, smt_time_budget=180,
                       use_cache=True, verbose=True)
        ok = res["status"] in ("PROVED", "CACHED") and res["cost"] is not None \
            and res["cost"] < prog_cost(spec)
        results.append({"name": name, "status": res["status"], "cost": res["cost"],
                        "stage": res["stage"], "ok": ok, "seconds": res["seconds"]})
        print(f"  → {res['status']} coût={res['cost']} étage={res['stage']} "
              f"({res['seconds']}s)")

    # Suite Lean complète revérifiée en une passe
    entries = []
    for (name, spec_text, consts, arity, _), r in zip(TARGETS, results):
        if not r["ok"]:
            continue
        spec = parse_spec_ir(spec_text)
        entry = cache._load().get(cache.fingerprint(spec, consts, arity))
        if entry is None:
            continue
        entries.append((name,
                        prog_to_lean(spec, consts, arity),
                        prog_to_lean([tuple(p) for p in entry["prog"]],
                                     entry["consts"], arity),
                        arity, f"coût={entry['cost']}"))
    suite_status = "SKIPPED"
    if entries:
        code = build_suite(entries)
        with open(SUITE, "w") as f:
            f.write(code)
        suite_status, info, _ = run_lean(code, SUITE, 1, keep=True)
        print(f"\n  SUITE CERTIFIÉE ({len(entries)} théorèmes) : {suite_status}")
        if suite_status != "OK":
            print("   ", str(info)[:500])

    n_ok = sum(1 for r in results if r["ok"])
    print("\n" + "═" * 70)
    print(f" RÉSULTAT : {n_ok}/{len(TARGETS)} découverts + prouvés, "
          f"suite : {suite_status} — {time.time() - t0:.1f}s")
    with open(os.path.join(SMOKE_DIR, "v13_smoke_results.json"), "w") as f:
        json.dump({"results": results, "suite": suite_status}, f, indent=2)
    ok = n_ok == len(TARGETS) and suite_status == "OK"
    print(f"  {'★ SMOKE PASS' if ok else '✗ SMOKE FAIL'}")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
