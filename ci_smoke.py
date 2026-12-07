"""Smoke test CI : compile le moteur Rust embarqué et vérifie que l'étage 1
trouve les candidats attendus sur 4 benchmarks rapides (sans Lean ni Bitwuzla)."""
import importlib.util

spec = importlib.util.spec_from_file_location("v12", "v12_ultime.py")
v12 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(v12)

rust_bin = v12.compile_rust()
print("moteur Rust compilé :", rust_bin)

EXPECTED_MAX_COST = {
    "opt_isolate_lsb": 2,
    "opt_branchless_min_u64": 2,
    "opt_branchless_max_s64": 2,
    "opt_rotate_xor_hash": 3,
}

for bench, want in EXPECTED_MAX_COST.items():
    cand, cost, ir = v12.run_rust_engine(rust_bin, bench, v12.STAGE1_MAX_COST, [])
    assert cand is not None, f"{bench} : aucun candidat trouvé"
    assert cost <= want, f"{bench} : coût {cost} > {want} attendu"
    print(f"  ✓ {bench} : coût={cost} → {cand}")

print("SMOKE OK")
