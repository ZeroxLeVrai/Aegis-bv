"""Tests V24.1 « Solid Gold Edition » — garde-fous de la mise à jour :

  * Partie 2 : profils de puissance (eco/balanced/max/extreme), --max-ram-mb
    custom, SEEN_BITS_MAX = 30 côté Rust, transmission de `seen_bits` ;
  * Partie 3 : mine d'or Lean 4 (`--lean-db`) — désactivée par défaut,
    ignorée si spec_cost < 4, candidats équivalents différentiels, jamais
    de PROVED direct ;
  * Partie 1 : non-régression SSA mem_vec (deux pointeurs %a/%b, aucun
    registre dupliqué) + CLI `--scan-file --vectorize-mem --rewrite-ir`
    sur `define void` ; let-bindings Lean 4 sur DAG partagé (mul_315) et
    byte-compat sans partage.

Aucun de ces accélérateurs n'affaiblit les oracles : chaque candidat lean_db
reste intégralement re-vérifié (diff_check + Bitwuzla + Lean 4) par le
pipeline.
"""
import io
import os
import random
import re
import shutil
import sys
import tempfile
import unittest
from contextlib import redirect_stdout
from unittest import mock

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PKG = os.path.join(ROOT, "aegis_bv")
for _p in (PKG, ROOT):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import cli  # noqa: E402
import ir  # noqa: E402
import lean_library  # noqa: E402
import mem_vec  # noqa: E402
import resources  # noqa: E402
from ir import prog_cost, prog_on_tests, prog_to_lean  # noqa: E402

HAVE_LEAN = shutil.which("lean") is not None

TWO_PTR_LL = """\
define void @f(ptr align 16 %a, ptr align 16 %b) {
entry:
  %pa0 = getelementptr inbounds i32, ptr %a, i64 0
  %pa1 = getelementptr inbounds i32, ptr %a, i64 1
  %pa2 = getelementptr inbounds i32, ptr %a, i64 2
  %pa3 = getelementptr inbounds i32, ptr %a, i64 3
  %pb0 = getelementptr inbounds i32, ptr %b, i64 0
  %pb1 = getelementptr inbounds i32, ptr %b, i64 1
  %pb2 = getelementptr inbounds i32, ptr %b, i64 2
  %pb3 = getelementptr inbounds i32, ptr %b, i64 3
  %x0 = load i32, ptr %pa0
  %x1 = load i32, ptr %pa1
  %x2 = load i32, ptr %pa2
  %x3 = load i32, ptr %pa3
  %y0 = load i32, ptr %pb0
  %y1 = load i32, ptr %pb1
  %y2 = load i32, ptr %pb2
  %y3 = load i32, ptr %pb3
  %s0 = add i32 %x0, %y0
  %s1 = add i32 %x1, %y1
  %s2 = add i32 %x2, %y2
  %s3 = add i32 %x3, %y3
  store i32 %s0, ptr %pa0
  store i32 %s1, ptr %pa1
  store i32 %s2, ptr %pa2
  store i32 %s3, ptr %pa3
  ret void
}
"""


def _raw_by_id(id_):
    for raw in lean_library._BUILTIN_RAW:
        if raw["id"] == id_:
            return raw
    raise AssertionError(f"entrée de catalogue absente : {id_}")


def _differentially_equivalent(spec, consts, cand, cand_consts, n_inputs,
                               width, rounds=200, seed=42):
    rng = random.Random(seed)
    mask = (1 << width) - 1
    for _ in range(rounds):
        pts = tuple(rng.getrandbits(min(width, 64)) & mask
                    for _ in range(n_inputs))
        t = [pts]
        va = prog_on_tests(spec, consts, n_inputs, t, width)[0]
        vb = prog_on_tests(cand, cand_consts, n_inputs, t, width)[0]
        if va != vb:
            return False
    return True


# ─────────────────────── Partie 2 : profils de puissance ──────────────────

class TestResourceProfiles(unittest.TestCase):
    def _plan(self, **kw):
        return resources.resolve_resource_plan(**kw)

    def test_eco_profile(self):
        plan = self._plan(profile="eco")
        self.assertEqual(plan["threads"], min(2, plan["cpus"]))
        self.assertEqual(plan["node_budget"], 10_000_000)
        self.assertEqual(plan["smt_budget"], 15)
        self.assertLessEqual(plan["ram_cap_mb"], 256)

    def test_balanced_profile_is_default(self):
        plan = self._plan()
        self.assertEqual(plan["profile"], "balanced")
        self.assertEqual(plan["node_budget"], 60_000_000)
        self.assertEqual(plan["smt_budget"], 300)
        self.assertEqual(resources.DEFAULT_PROFILE, "balanced")

    def test_max_profile(self):
        plan = self._plan(profile="max")
        self.assertEqual(plan["threads"], plan["cpus"])
        self.assertEqual(plan["node_budget"], 500_000_000)
        self.assertEqual(plan["smt_budget"], 600)
        self.assertLessEqual(plan["ram_cap_mb"], 4096)

    def test_extreme_profile_enables_experiments(self):
        plan = self._plan(profile="extreme")
        self.assertEqual(plan["node_budget"], 2_000_000_000)
        self.assertEqual(plan["smt_budget"], 1200)
        self.assertLessEqual(plan["ram_cap_mb"], 16384)
        self.assertEqual(plan["env"], {"AEGIS_KB": "1",
                                       "AEGIS_ENGINE_MULTIWIDTH": "1",
                                       "AEGIS_SIMD_SYNTH": "1"})
        for other in ("eco", "balanced", "max"):
            self.assertEqual(self._plan(profile=other)["env"], {})

    def test_unknown_profile_rejected(self):
        with self.assertRaises(ValueError):
            self._plan(profile="turbo")

    def test_custom_max_ram_mb(self):
        plan = self._plan(profile="balanced", max_ram_mb=128)
        self.assertEqual(plan["ram_cap_mb"], 128)
        self.assertGreaterEqual(plan["node_budget"], 10_000_000)
        self.assertLessEqual(plan["node_budget"], 2_000_000_000)
        floor = self._plan(profile="balanced", max_ram_mb=1)
        self.assertEqual(floor["ram_cap_mb"], 32)

    def test_explicit_overrides_win(self):
        plan = self._plan(profile="eco", threads=7, node_budget=123,
                          smt_budget=9)
        self.assertEqual((plan["threads"], plan["node_budget"],
                          plan["smt_budget"]), (7, 123, 9))

    def test_seen_bits_formula_and_bounds(self):
        plan = self._plan(profile="balanced", max_ram_mb=128)
        expected = max(10, min(30, int((128 * 1024 * 1024 * 0.75) // 8)
                               .bit_length() - 1))
        self.assertEqual(plan["seen_bits"], expected)
        self.assertGreaterEqual(plan["seen_bits"], 10)
        self.assertLessEqual(plan["seen_bits"],
                             resources._SEEN_BITS_MAX)
        self.assertEqual(resources._SEEN_BITS_MAX, 30)
        self.assertEqual(resources.seen_bits_for_ram(1024 * 1024), 30)
        self.assertGreaterEqual(resources.seen_bits_for_ram(32), 10)
        self.assertLessEqual(
            resources.seen_bits_for_ram(64),
            resources.seen_bits_for_ram(65536))

    def test_seen_bits_max_in_rust_source(self):
        with open(os.path.join(PKG, "engine.rs"), encoding="utf-8") as f:
            src = f.read()
        self.assertIn("const SEEN_BITS_MAX: usize = 30;", src)
        self.assertNotIn("SEEN_BITS_MAX: usize = 22", src)
        self.assertIn("budget.saturating_mul(2)", src)

    def test_telemetry_line_reports_seen_bits(self):
        plan = self._plan(profile="eco", max_ram_mb=64)
        line = " ".join(str(x) for x in resources.telemetry(plan))
        self.assertIn(str(plan["seen_bits"]), line)
        self.assertIn(str(plan["ram_cap_mb"]), line)


# ─────────────────────── Partie 3 : mine d'or Lean 4 ──────────────────────

class TestLeanDb(unittest.TestCase):
    def setUp(self):
        self._cache = tempfile.TemporaryDirectory()
        self._old_db = lean_library.DB_PATH
        lean_library.DB_PATH = os.path.join(self._cache.name,
                                            "lean_bitvec_db.json")
        lean_library.reset_db()
        os.environ.pop("AEGIS_LEAN_DB", None)

    def tearDown(self):
        os.environ.pop("AEGIS_LEAN_DB", None)
        lean_library.DB_PATH = self._old_db
        lean_library.reset_db()
        self._cache.cleanup()

    def test_catalog_valid(self):
        ids = lean_library.catalog_ids()
        self.assertGreaterEqual(len(ids), 10)
        for expected in ("avg_floor_redundant_or", "avg_ceil_redundant_xor",
                         "byte_swap16_w16", "byte_swap32_w64",
                         "abs_select_to_sshift", "umin_arith_to_select",
                         "smear8_shift_to_mask"):
            self.assertIn(expected, ids)
        db = lean_library.get_db()
        self.assertEqual(len(db), len(ids))

    def test_disabled_by_default(self):
        raw = _raw_by_id("demorgan_nand_to_and")
        self.assertIsNone(lean_library.propose_lean_db(
            raw["spec"], raw["consts"], raw["n_inputs"],
            width=raw["width"], use_lean_db=False))

    def test_opt_in_via_env(self):
        raw = _raw_by_id("demorgan_nand_to_and")
        os.environ["AEGIS_LEAN_DB"] = "1"
        try:
            got = lean_library.propose_lean_db(
                raw["spec"], raw["consts"], raw["n_inputs"],
                width=raw["width"], use_lean_db=False)
            self.assertIsNotNone(got)
        finally:
            os.environ.pop("AEGIS_LEAN_DB", None)

    def test_ignored_below_min_spec_cost(self):
        raw = _raw_by_id("smear8_shift_to_mask")
        cheap = [("add", 0, 4, 0, 0)]
        self.assertLess(prog_cost(cheap), 4)
        self.assertIsNone(lean_library.propose_lean_db(
            cheap, raw["consts"], raw["n_inputs"],
            width=raw["width"], use_lean_db=True))

    def test_no_gain_means_no_proposal(self):
        raw = _raw_by_id("umin_arith_to_select")
        self.assertIsNone(lean_library.propose_lean_db(
            raw["cand"], raw["consts"], raw["n_inputs"],
            width=raw["width"], use_lean_db=True))

    def test_proposals_never_prove(self):
        for id_ in lean_library.catalog_ids():
            raw = _raw_by_id(id_)
            got = lean_library.propose_lean_db(
                raw["spec"], raw["consts"], raw["n_inputs"],
                width=raw["width"], use_lean_db=True)
            self.assertIsInstance(got, tuple)
            cand, cand_consts, cost = got
            self.assertIsInstance(cand, list)
            self.assertIsInstance(cand_consts, list)
            self.assertLess(cost, prog_cost([tuple(p) for p in raw["spec"]]))

    def test_avg_floor_and_byte_swap16_variants(self):
        for id_ in ("avg_floor_redundant_or", "byte_swap16_w16"):
            raw = _raw_by_id(id_)
            cand, cand_consts, cost = lean_library.propose_lean_db(
                raw["spec"], raw["consts"], raw["n_inputs"],
                width=raw["width"], use_lean_db=True)
            self.assertLess(cost, prog_cost([tuple(p) for p in raw["spec"]]))
            self.assertTrue(_differentially_equivalent(
                [tuple(p) for p in raw["spec"]], raw["consts"],
                cand, cand_consts, raw["n_inputs"], raw["width"]))

    def test_canonical_matching_swaps_commutative_operands(self):
        raw = _raw_by_id("demorgan_nand_to_and")
        swapped = [(inst[0], inst[2], inst[1]) + tuple(inst[3:])
                   for inst in raw["spec"]]
        cand, _cc, _cost = lean_library.propose_lean_db(
            swapped, raw["consts"], raw["n_inputs"],
            width=raw["width"], use_lean_db=True)
        self.assertIsNotNone(cand)

    def test_sync_lean_db_rejects_invalid_entries(self):
        raw = _raw_by_id("smear4_shift_to_mask")
        good = {"id": "add_zero_collapse", "source": "test pack",
                "width": 64, "n_inputs": 1,
                "consts": [0, 1],
                "spec": [["add", 0, 1, 0, 0], ["add", 3, 1, 0, 0],
                         ["add", 4, 1, 0, 0]],
                "cand": [["add", 0, 1, 0, 0]]}
        bad = {"id": "wrong_semantics", "width": 64, "n_inputs": 1,
               "consts": [0, 1], "spec": good["spec"],
               "cand": [["sub", 0, 1, 0, 0]]}
        with tempfile.TemporaryDirectory() as td:
            path = os.path.join(td, "pack.json")
            import json
            with open(path, "w", encoding="utf-8") as f:
                json.dump({"entries": [good, bad]}, f)
            before = lean_library.db_stats()[1]
            ok, rejected, _out = lean_library.sync_lean_db(path=path)
            self.assertEqual(ok, 1)
            self.assertEqual(rejected, 1)
            self.assertEqual(lean_library.db_stats()[1], before + 1)

    def test_pipeline_stage_wired(self):
        with open(os.path.join(PKG, "pipeline.py"), encoding="utf-8") as f:
            src = f.read()
        self.assertIn('"lean_db"', src)
        self.assertIn("propose_lean_db", src)


# ───────────────── Partie 1 : SSA mem_vec + CLI vectorize-mem ─────────────

class TestMemVecSsaRegression(unittest.TestCase):
    def test_two_pointers_unique_registers(self):
        new, fused = mem_vec.vectorize_mem(TWO_PTR_LL, certify=False)
        self.assertEqual(fused, [("add", "%a")])
        defs = re.findall(r"^  (%[\w.$-]+) =", new, re.M)
        dupes = sorted(d for d in set(defs) if defs.count(d) > 1)
        self.assertEqual(dupes, [], msg=f"registres SSA dupliqués : {dupes}")
        self.assertIn("%mv1va", new)
        self.assertIn("%mv1vb", new)
        self.assertNotIn("%mv1vptr", new)

    def test_vectorize_file_rewrites_define_void(self):
        with tempfile.TemporaryDirectory() as td:
            path = os.path.join(td, "in.ll")
            with open(path, "w", encoding="utf-8") as f:
                f.write(TWO_PTR_LL)
            with mock.patch.object(mem_vec, "certify_kernel",
                                   return_value=True):
                fused, _ = mem_vec.vectorize_file(path, certify=True)
            self.assertEqual(fused, [("add", "%a")])
            with open(path, encoding="utf-8") as f:
                self.assertIn("%mv1va", f.read())

    def test_cli_scan_file_vectorize_rewrite_ir(self):
        with tempfile.TemporaryDirectory() as td:
            path = os.path.join(td, "in.ll")
            out = os.path.join(td, "out.ll")
            for p in (path, out):
                with open(p, "w", encoding="utf-8") as f:
                    f.write(TWO_PTR_LL)
            failed = {"status": "FAILED", "cost": None, "spec_cost": 0,
                      "stage": None, "prog": None, "consts": None,
                      "lean": None, "lean_s": 0.0, "seconds": 0.0}
            with mock.patch.object(mem_vec, "certify_kernel",
                                   return_value=True), \
                    mock.patch.object(cli, "optimize", return_value=failed), \
                    redirect_stdout(io.StringIO()):
                code = cli.main(["--scan-file", path, "--rewrite-ir", out,
                                 "--vectorize-mem", "--no-cache",
                                 "--profile", "eco"])
            self.assertEqual(code, 0)
            # V24.1.1 : le résultat vectorisé va vers --rewrite-ir ; le
            # fichier --scan-file n'est JAMAIS écrasé quand les chemins
            # diffèrent (les constantes TWO_PTR_LL ne doivent plus y être
            # vectorisées : registre %mv1va absent du source).
            with open(out, encoding="utf-8") as f:
                self.assertIn("%mv1va", f.read())
            with open(path, encoding="utf-8") as f:
                self.assertNotIn("%mv1va", f.read())


# ─────────────────── Partie 1 : let-bindings Lean 4 (DAG) ─────────────────

class TestLeanLetBindings(unittest.TestCase):
    def test_shared_dag_emits_let_bindings(self):
        import const_mul
        prog, cconsts, _cost = const_mul.synthesize(
            [("mul", 0, 1, 0, 0)], [315], 1, width=64)
        self.assertIsNotNone(prog)
        self.assertGreaterEqual(len(prog), 3)
        code = prog_to_lean(prog, cconsts, 1, None, 64)
        self.assertIn("let t0 := ", code)
        self.assertIn("let t1 := ", code)
        self.assertIn("(t2 - t1)", code)
        self.assertFalse(code.startswith("("))

    def test_no_sharing_stays_inline(self):
        code = prog_to_lean([("shl", 0, 3, 0, 3), ("add", 4, 0, 0, 0)],
                            [0, 1, 3], 1, None, 64)
        self.assertEqual(code, "((x <<< 3) + x)")
        self.assertNotIn("let ", code)

    @unittest.skipUnless(HAVE_LEAN, "lean absent (PATH)")
    def test_mul315_lean_ok(self):
        import const_mul
        from lean_judge import certify
        prog, cconsts, _cost = const_mul.synthesize(
            [("mul", 0, 1, 0, 0)], [315], 1, width=64)
        targ = prog_to_lean([("mul", 0, 1, 0, 0)], [315], 1, None, 64)
        cand = prog_to_lean(prog, cconsts, 1, None, 64)
        status, _info, _dt = certify("v241_mul315", targ, cand, 1, width=64)
        self.assertEqual(status, "OK")


if __name__ == "__main__":
    unittest.main()
