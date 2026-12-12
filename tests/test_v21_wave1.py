"""Tests V21.1 — const-mul natif, mode --fast, CEX en tête L1, panel calibré.

Cœur exécutable sans outil externe (étages mockés) ; validations natives
gardées par @unittest.skipUnless. Aucune revendication de minimalité.
"""
import os
import random
import shutil
import sys
import unittest
from unittest import mock

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PKG = os.path.join(ROOT, "aegis_bv")
for _p in (PKG, ROOT):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import const_mul  # noqa: E402
import pipeline  # noqa: E402
from ir import base_tests, parse_spec_ir, prog_cost, prog_on_tests  # noqa: E402

HAVE_RUSTC = shutil.which("rustc") is not None


def _equiv(c, prog, cc, width=64, n=128):
    rng = random.Random(0xC0FFEE + c)
    tests = list(base_tests(1, width))
    tests += [(rng.getrandbits(width), 0) for _ in range(n)]
    return (prog_on_tests([("mul", 0, 1, 0, 0)], [c], 1, tests, width)
            == prog_on_tests(prog, cc, 1, tests, width))


@unittest.skipUnless(HAVE_RUSTC, "rustc indisponible")
class TestConstMulNative(unittest.TestCase):
    def test_native_chain_equivalent(self):
        for c in (45, 73, 7, 105, 21, 315, 191):
            r = const_mul.synthesize([("mul", 0, 1, 0, 0)], [c], 1)
            self.assertIsNotNone(r, msg=f"C={c}")
            prog, cc, cost = r
            self.assertLess(cost, 5)
            self.assertTrue(_equiv(c, prog, cc), msg=f"C={c}")

    def test_native_matches_python_chain_same_budget(self):
        import engine
        for c in (45, 73, 105):
            py = const_mul._shortest_chain(c, 64)
            rust, st = engine.run_const_mul(
                c, width=64, max_ops=4,
                node_budget=const_mul.CHAIN_NODE_BUDGET)
            self.assertEqual(st, "FOUND", msg=f"C={c}")
            self.assertEqual(rust, py, msg=f"C={c} : ordre d'exploration divergent")

    def test_python_fallback_env(self):
        with mock.patch.dict(os.environ, {"AEGIS_CONST_MUL_PY": "1"}):
            r = const_mul.synthesize([("mul", 0, 1, 0, 0)], [73], 1)
            self.assertIsNotNone(r)
            self.assertTrue(_equiv(73, r[0], r[1]))

    def test_corrupt_native_chain_falls_back(self):
        bad = (("add", 999, 1, 0),)  # coefficient absent → KeyError au replay
        with mock.patch("engine.run_const_mul", return_value=(bad, "FOUND")):
            r = const_mul.synthesize([("mul", 0, 1, 0, 0)], [73], 1)
            self.assertIsNotNone(r)
            self.assertTrue(_equiv(73, r[0], r[1]))

    def test_protocol_garbage_is_error_not_crash(self):
        import engine
        chain, st = engine.run_const_mul(73, width=64, engine_bin="/bin/false")
        self.assertIsNone(chain)
        self.assertIn(st, ("ERROR", "INVALID_SPEC"))


class TestFastMode(unittest.TestCase):
    SPEC = parse_spec_ir("mul:0,4")
    CONSTS = [0, 1, 3, 73]

    def _run(self, fast):
        cm = const_mul.synthesize(self.SPEC, self.CONSTS, 1)
        self.assertIsNotNone(cm)
        calls = {"rust": 0, "smt": 0}

        def rust(*a, **k):
            calls["rust"] += 1
            return (None, 0, "EXHAUSTED_NO_CANDIDATE")

        def smt(*a, **k):
            calls["smt"] += 1
            return (None, None, None, "UNKNOWN")

        with mock.patch.object(pipeline, "optimize_ir", return_value=None), \
             mock.patch.object(pipeline.const_mul, "synthesize", return_value=cm), \
             mock.patch.object(pipeline.engine, "compile_engine", return_value=None), \
             mock.patch.object(pipeline.engine, "run_engine", side_effect=rust), \
             mock.patch.object(pipeline, "synthesize_with_consts", side_effect=smt), \
             mock.patch.object(pipeline, "verify_candidate", return_value=(True, None)), \
             mock.patch.object(pipeline, "certify_ex", return_value=("OK", "", 0.0, None)), \
             mock.patch.object(pipeline, "record_rule", return_value=None), \
             mock.patch.object(pipeline.cache_mod, "lookup", return_value=None):
            res = pipeline.optimize(self.SPEC, self.CONSTS, 1, max_cost=4,
                                    smt_instrs=4, use_cache=False,
                                    verbose=False, fast=fast)
        return res, calls

    def test_fast_skips_search_when_gain_known(self):
        res, calls = self._run(True)
        self.assertEqual(res["status"], "PROVED")
        self.assertEqual(calls, {"rust": 0, "smt": 0})

    def test_default_skips_search_after_specialized_gain(self):
        res, calls = self._run(False)
        self.assertEqual(res["status"], "PROVED")
        self.assertEqual(calls, {"rust": 0, "smt": 0})


@unittest.skipUnless(HAVE_RUSTC, "rustc indisponible")
class TestCexFirstL1(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        import engine
        cls.engine = engine
        engine.compile_engine()

    def test_cex_found_fully_equal(self):
        spec = parse_spec_ir("mul:0,4")
        cexs = [(3, 0), (0xFFFFFFFF, 0), (0x123456789ABCDEF0, 0)]
        prog, cost, st = self.engine.run_engine(
            spec, [0, 1, 3, 73], 1, max_cost=4, cexs=cexs,
            node_budget=40_000_000, threads=1)
        self.assertEqual(st, "FOUND")
        rng = random.Random(99)
        tests = list(base_tests(1)) + cexs
        tests += [(rng.getrandbits(64), 0) for _ in range(128)]
        self.assertEqual(prog_on_tests(prog, [0, 1, 3, 73], 1, tests),
                         prog_on_tests(spec, [0, 1, 3, 73], 1, tests))

    def test_deterministic_with_cex(self):
        spec = parse_spec_ir("mul:0,4")
        kw = dict(cexs=[(7, 0)], node_budget=40_000_000, threads=1)
        a = self.engine.run_engine(spec, [0, 1, 3, 73], 1, max_cost=4, **kw)
        b = self.engine.run_engine(spec, [0, 1, 3, 73], 1, max_cost=4, **kw)
        self.assertEqual(a, b)


class TestPanelCalibration(unittest.TestCase):
    def test_masked_targets_cap_at_one(self):
        import bench_compare
        d = {e[0]: e for e in bench_compare.PANEL}
        self.assertEqual(d["masked_byte"][4], 1)
        self.assertEqual(d["inc_mask"][4], 1)

    def test_replaced_specs_cost_six_cap_five(self):
        import bench_compare
        d = {e[0]: e for e in bench_compare.PANEL}
        for name in ("avg_floor", "avg_ceil", "smear4"):
            self.assertEqual(prog_cost(parse_spec_ir(d[name][1])), 6, msg=name)
            self.assertEqual(d[name][4], 5, msg=name)


if __name__ == "__main__":
    unittest.main()
