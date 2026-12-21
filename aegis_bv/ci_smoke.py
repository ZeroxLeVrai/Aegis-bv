"""Aegis-bv — CI smoke : découverte FROM SCRATCH + preuve Lean en lot."""

import json
import os
import sys
import tempfile
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

from ir import LeanConfig, parse_spec_ir, prog_cost, prog_to_lean  # noqa: E402
from lean_judge import build_suite, certify_batch, run_lean        # noqa: E402
from pipeline import optimize                                      # noqa: E402
import cache                                                       # noqa: E402
import egraph                                                      # noqa: E402

TARGETS = [
    ("aegis_mul73", "mul:0,4", [0, 1, 3, 73], 1, 4),
    ("aegis_isolate", "sub:0,2;and:0,3;xor:0,4", [0, 1], 1, 2),
    ("aegis_rot_hash", "shl:0,3;lshr:0,4;or:6,7;add:0,5;xor:8,9", [0, 1, 7, 57, 11400714819323198485], 1, 3),
    ("aegis_abs", "lshr:0,3;icmpeq:4,2;sub:1,0;select:5,6,0", [0, 1, 63], 1, 3),
    ("aegis_mul45", "mul:0,6", [0, 1, 2, 3, 5, 45], 1, 4),
]
SMOKE_DIR = tempfile.mkdtemp(prefix="aegis_smoke_")
SUITE = os.path.join(SMOKE_DIR, "Optimized.lean")
RESULTS_PATH = os.path.join(HERE, "aegis_smoke_results.json")


def main():
    t0 = time.time()
    # Isoler les états mutables AVANT le premier accès cache/règles.
    os.environ["AEGIS_CACHE"] = os.path.join(SMOKE_DIR, "verified_cache.json")
    os.environ["AEGIS_RULES"] = os.path.join(SMOKE_DIR, "learned_rules.json")
    cache.clear()
    egraph._RULES_CACHE.update(path=None, mtime=None, rules=[])
    print("═" * 70)
    print(" Aegis-bv SMOKE — découverte from scratch, juge Lean 4 en lot")
    print("═" * 70)
    # Une seule découverte lourde à la fois : Rust et Bitwuzla consomment
    # chacun les ressources disponibles, et se concurrencer à 2 cœurs rend
    # le smoke instable (OOM / rust=ERROR).
    per_threads = max(1, min(2, os.cpu_count() or 1))

    def discover(target):
        name, spec_text, consts, arity, expect_cost = target
        res = optimize(parse_spec_ir(spec_text), consts, arity, name=name, max_cost=expect_cost,
                       smt_instrs=expect_cost, node_budget=40_000_000, engine_timeout=420,
                       smt_time_budget=60, smt_bonus_s=2, use_cache=True, verbose=False,
                       lean="defer", engine_threads=per_threads)
        return (name, spec_text, consts, arity, res)

    results = []; pendings = []
    for name, spec_text, consts, arity, res in map(discover, TARGETS):
        results.append({"name": name, "status": res["status"], "cost": res["cost"],
                        "stage": res["stage"], "ok": False, "seconds": res["seconds"]})
        print(f"\n▶ {name}  (coût spec = {prog_cost(parse_spec_ir(spec_text))})")
        print(f"  → {res['status']} coût={res['cost']} étage={res['stage']} ({res['seconds']}s)")
        pendings.append((name, spec_text, consts, arity, res))
    entries = []
    for name, spec_text, consts, arity, res in pendings:
        if res["status"] == "CANDIDATE":
            entries.append((name, res["targ_lean"], res["cand_lean"], arity))
        elif res["status"] in ("CACHED", "CACHED_EXHAUSTIVE"):
            entry = cache._load().get(cache.fingerprint(parse_spec_ir(spec_text), consts, arity))
            if entry is not None:
                entries.append((name, prog_to_lean(parse_spec_ir(spec_text), consts, arity),
                                prog_to_lean([tuple(p) for p in entry["prog"]], entry["consts"], arity), arity))
    suite_status = "SKIPPED"; batch = {}
    if entries:
        batch, _code, dt = certify_batch(entries, SUITE)
        suite_status = "OK" if all(s == "OK" for s, _, _ in batch.values()) else "PARTIAL"
        print(f"\nJUGE LEAN EN LOT ({len(entries)} théorèmes, {dt:.1f}s) : {suite_status}")
        for name, (st, info, _dt) in batch.items():
            if st != "OK":
                print(f"    ✗ {name} : {str(info)[:300]}")
    if suite_status == "PARTIAL":
        for (name, spec_text, consts, arity, res) in pendings:
            if batch.get(name, (None,))[0] == "OK" or res["status"] not in ("CANDIDATE", "CACHED", "CACHED_EXHAUSTIVE"):
                continue
            spec = parse_spec_ir(spec_text)
            cfg = LeanConfig(use_slt=False, use_sshr=False)
            if res["status"] == "CANDIDATE":
                targ = prog_to_lean(spec, consts, arity, cfg); cand = prog_to_lean(res["prog"], res["consts"], arity, cfg)
            else:
                entry = cache._load().get(cache.fingerprint(spec, consts, arity))
                if entry is None:
                    continue
                targ = prog_to_lean(spec, consts, arity, cfg)
                cand = prog_to_lean([tuple(p) for p in entry["prog"]], entry["consts"], arity, cfg)
            st, info, _ = run_lean(build_suite([(name, targ, cand, arity, "repli")]), SUITE, 1, keep=True)
            batch[name] = (st, info, 0.0)
            if st == "OK":
                suite_status = "OK"; print(f"    ✓ {name} : repli portable OK")
    for i, (name, spec_text, consts, arity, res) in enumerate(pendings):
        st = batch.get(name, ("FAIL", "pas de candidat", 0.0))[0]
        ok = st == "OK" and res["cost"] is not None and res["cost"] < prog_cost(parse_spec_ir(spec_text))
        results[i]["ok"] = ok; results[i]["status"] = "PROVED" if ok else results[i]["status"]
        if ok and res["status"] == "CANDIDATE":
            spec = parse_spec_ir(spec_text)
            cache.store(cache.fingerprint(spec, consts, arity),
                        cache.build_entry(name, spec, consts, res["prog"], res["consts"], arity,
                                          res["lean"], cost=res["cost"]))
            try:
                egraph.record_rule(name, spec, consts, res["prog"], res["consts"], arity, res["lean"])
            except Exception:
                pass
    n_ok = sum(1 for r in results if r["ok"])
    print("\n" + "═" * 70)
    print(f" RÉSULTAT : {n_ok}/{len(TARGETS)} découverts + prouvés, suite : {suite_status} — {time.time() - t0:.1f}s")
    with open(RESULTS_PATH, "w", encoding="utf-8") as f:
        json.dump({"results": results, "suite": suite_status}, f, indent=2)
    ok = n_ok == len(TARGETS) and suite_status == "OK"
    print(f"  {'★ SMOKE PASS' if ok else '✗ SMOKE FAIL'}")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
