"""Tests V19.1 — budget global Rust, extraction e-graph, const_mul, watchdog SMT.

Garde-fous de la passe audit-driven V19.1 :
  - P0 : le budget Rust est GLOBAL (workers + niveaux + vagues + fallback) ;
    un budget épuisé donne BUDGET_EXHAUSTED, jamais EXHAUSTED_NO_CANDIDATE ;
  - P1 : extract() honore `cache` (mémoïsation) et reste déterministe ;
  - P2 : const_mul remplace x*C par une chaîne add/sub/shl équivalente,
    SSA-valide, uniquement à gain strict ;
  - P2 : le watchdog Bitwuzla isole le solveur (SAT/UNSAT/UNKNOWN/TIMEOUT/
    CRASH distincts, kill au deadline, opt-out AEGIS_SMT_INPROC=1).
"""

import os
import importlib.util
import random
import shutil
import subprocess
import sys
import unittest
from unittest import mock

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
AEGIS = os.path.join(ROOT, "aegis_bv")
for _p in (AEGIS, ROOT):
    if _p not in sys.path:
        sys.path.insert(0, _p)

from ir import base_tests, parse_spec_ir, prog_on_tests  # noqa: E402

HAVE_RUSTC = shutil.which("rustc") is not None
HAVE_BITWUZLA = importlib.util.find_spec("bitwuzla") is not None


@unittest.skipUnless(HAVE_RUSTC, "rustc indisponible")
class TestGlobalBudget(unittest.TestCase):
    """P0 — le budget annoncé borne le travail total (compteur partagé)."""

    @classmethod
    def setUpClass(cls):
        import engine
        cls.engine = engine
        engine.compile_engine()

    def test_budget_zero_reports_budget_exhausted(self):
        prog, cost, status = self.engine.run_engine(
            parse_spec_ir("xor:0,1"), [0, 1], 2, max_cost=4, node_budget=0)
        self.assertIsNone(prog)
        self.assertEqual(status, "BUDGET_EXHAUSTED")

    def test_tiny_budget_reports_budget_exhausted(self):
        # mul73 exige ~361k nœuds : 50k doivent suffire à épuiser le compteur
        # GLOBAL → BUDGET_EXHAUSTED (l'ancien budget par worker/niveau pouvait
        # répondre EXHAUSTED_NO_CANDIDATE).
        prog, cost, status = self.engine.run_engine(
            parse_spec_ir("mul:0,4"), [0, 1, 3, 73], 1, max_cost=4,
            node_budget=50_000, threads=1)
        self.assertIsNone(prog)
        self.assertEqual(status, "BUDGET_EXHAUSTED")

    def test_healthy_budget_still_finds_mul73(self):
        spec = parse_spec_ir("mul:0,4")
        prog, cost, status = self.engine.run_engine(
            spec, [0, 1, 3, 73], 1, max_cost=4, node_budget=40_000_000,
            threads=1)
        self.assertEqual(status, "FOUND")
        self.assertEqual(cost, 4)
        tests = list(base_tests(1)) + [(random.getrandbits(64), 0)
                                       for _ in range(64)]
        self.assertEqual(prog_on_tests(prog, [0, 1, 3, 73], 1, tests),
                         prog_on_tests(spec, [0, 1, 3, 73], 1, tests))


class TestExtractV19(unittest.TestCase):
    """P1 — extract() : mémoïsation via `cache`, déterminisme conservé."""

    @staticmethod
    def _saturated(expr, n_inputs=1, consts=(0, 1)):
        from egraph import EGraph, saturate
        from frontend import parse_expr
        extra = [c for c in consts if c not in (0, 1)]
        spec = parse_expr(expr, n_inputs, extra_consts=extra)
        g = EGraph()
        root = g.from_ir(spec[0], list(spec[1]), n_inputs)
        saturate(g, max_rounds=6)
        return g, root

    def test_cache_dict_is_populated_and_reused(self):
        from egraph import extract
        g, root = self._saturated("((x << 7) | (x >> 57))")
        t1 = extract(g, root)
        cache = {}
        t2 = extract(g, root, cache=cache)
        self.assertEqual(t1, t2)
        self.assertTrue(len(cache) > 0)
        t3 = extract(g, root, cache=cache)
        self.assertEqual(t2, t3)

    def test_cache_matches_fresh_call(self):
        from egraph import extract
        g, root = self._saturated("(x + y) - y", 2)
        fresh = extract(g, root)
        cache = {}
        self.assertEqual(extract(g, root, cache=cache), fresh)

    def test_non_dict_cache_ignored(self):
        from egraph import extract
        g, root = self._saturated("(x ^ y) ^ y", 2)
        t1 = extract(g, root)
        t2 = extract(g, root, cache="pas-un-dict")
        self.assertEqual(t1, t2)


class TestConstMul(unittest.TestCase):
    """P2 — x*C via chaînes addition/soustraction/décalage."""

    @staticmethod
    def _diff_ok(spec_prog, spec_consts, prog, cconsts, n_inputs, width=64):
        rng = random.Random(0xC0FFEE)
        tests = list(base_tests(n_inputs))
        for _ in range(128):
            tests.append((rng.getrandbits(width),
                          rng.getrandbits(width) if n_inputs == 2 else 0))
        return (prog_on_tests(spec_prog, spec_consts, n_inputs, tests, width)
                == prog_on_tests(prog, cconsts, n_inputs, tests, width))

    def test_mul45_cost4(self):
        import const_mul
        r = const_mul.synthesize([("mul", 0, 1, 0, 0)], [45], 1)
        self.assertIsNotNone(r)
        prog, cconsts, cost = r
        self.assertLess(cost, 5)
        self.assertTrue(self._diff_ok([("mul", 0, 1, 0, 0)], [45],
                                      prog, cconsts, 1))

    def test_mul73_cost4(self):
        import const_mul
        prog, cconsts, cost = const_mul.synthesize(
            [("mul", 0, 1, 0, 0)], [73], 1)
        self.assertLess(cost, 5)
        self.assertTrue(self._diff_ok([("mul", 0, 1, 0, 0)], [73],
                                      prog, cconsts, 1))

    def test_mul7_cost2(self):
        import const_mul
        prog, cconsts, cost = const_mul.synthesize(
            [("mul", 0, 1, 0, 0)], [7], 1)
        self.assertEqual(cost, 2)
        self.assertTrue(self._diff_ok([("mul", 0, 1, 0, 0)], [7],
                                      prog, cconsts, 1))

    def test_no_gain_returns_none(self):
        import const_mul
        self.assertIsNone(const_mul.synthesize([("mul", 0, 1, 0, 0)], [1000], 1))
        self.assertIsNone(const_mul.synthesize([("mul", 0, 1, 0, 0)], [1], 1))

    def test_non_mul_spec_returns_none(self):
        import const_mul
        self.assertIsNone(const_mul.synthesize([("add", 0, 1, 0, 0)], [45], 1))
        self.assertIsNone(const_mul.synthesize(
            [("mul", 0, 1, 0, 0), ("add", 2, 0, 0, 0)], [45], 1))

    def test_emitted_prog_is_ssa_valid(self):
        import const_mul
        import cache as cache_mod
        for c in (45, 73, 7, 105, 21):
            r = const_mul.synthesize([("mul", 0, 1, 0, 0)], [c], 1)
            if r is None:
                continue
            prog, cconsts, _ = r
            self.assertTrue(cache_mod._validate_prog(prog, cconsts, 1),
                            msg=f"C={c} : prog non SSA-valide")

    def test_width8(self):
        import const_mul
        r = const_mul.synthesize([("mul", 0, 1, 0, 0)], [45], 1, width=8)
        if r is not None:
            prog, cconsts, cost = r
            self.assertLess(cost, 5)
            self.assertTrue(self._diff_ok([("mul", 0, 1, 0, 0)], [45],
                                          prog, cconsts, 1, width=8))


class TestSmtWatchdog(unittest.TestCase):
    """P2 — processus Bitwuzla isolé, statuts distincts, opt-out."""

    @classmethod
    def setUpClass(cls):
        import smt_synth
        cls.smt = smt_synth

    def setUp(self):
        os.environ.pop("AEGIS_SMT_INPROC", None)

    def tearDown(self):
        os.environ.pop("AEGIS_SMT_INPROC", None)

    @unittest.skipUnless(HAVE_BITWUZLA, "module Python Bitwuzla indisponible")
    def test_unsat_true_equivalence(self):
        # (x + x) == (x << 1) : preuve complète, via le processus isolé.
        status, cex = self.smt.symbolic_equiv_ir_status(
            [("add", 0, 0, 0, 0)], [("shl", 0, 1, 0, 0)], [1], 1, timeout_s=30)
        self.assertEqual(status, "UNSAT")
        self.assertIsNone(cex)

    @unittest.skipUnless(HAVE_BITWUZLA, "module Python Bitwuzla indisponible")
    def test_sat_returns_counterexample(self):
        status, cex = self.smt.symbolic_equiv_ir_status(
            [("add", 0, 0, 0, 0)], [("xor", 0, 0, 0, 0)], [1], 1, timeout_s=30)
        self.assertEqual(status, "SAT")
        self.assertIsInstance(cex, tuple)
        self.assertEqual(len(cex), 2)

    @unittest.skipUnless(HAVE_BITWUZLA, "module Python Bitwuzla indisponible")
    def test_wrapper_keeps_ok_cex_contract(self):
        ok, cex = self.smt.symbolic_equiv_ir(
            [("add", 0, 0, 0, 0)], [("shl", 0, 1, 0, 0)], [1], 1, timeout_s=30)
        self.assertTrue(ok)
        self.assertIsNone(cex)
        ok, cex = self.smt.symbolic_equiv_ir(
            [("add", 0, 0, 0, 0)], [("xor", 0, 0, 0, 0)], [1], 1, timeout_s=30)
        self.assertFalse(ok)
        self.assertIsNotNone(cex)

    @unittest.skipUnless(HAVE_BITWUZLA, "module Python Bitwuzla indisponible")
    def test_inproc_opt_out(self):
        os.environ["AEGIS_SMT_INPROC"] = "1"
        with mock.patch.object(self.smt, "_get_watchdog",
                               side_effect=AssertionError("watchdog désactivé")):
            status, _ = self.smt.symbolic_equiv_ir_status(
                [("add", 0, 0, 0, 0)], [("shl", 0, 1, 0, 0)], [1], 1,
                timeout_s=30)
        self.assertEqual(status, "UNSAT")

    def test_timeout_kills_worker_then_respawns(self):
        wd = self.smt.SmtWatchdog()
        sleeper = [sys.executable, "-c",
                   "import json; print(json.dumps({'ready': True}), flush=True);"
                   "import time; time.sleep(120)"]
        with mock.patch.object(wd, "_worker_cmd", return_value=sleeper):
            self.assertTrue(wd._spawn())
            self.assertIsNotNone(wd.proc)
            with mock.patch.object(wd, "_recv", return_value=None):
                status, cex = wd.equivalence(
                    [("add", 0, 0, 0, 0)], [("shl", 0, 1, 0, 0)], [1], 1,
                    None, 64, 1)
            self.assertEqual(status, "TIMEOUT")
            self.assertIsNone(cex)
            self.assertIsNone(wd.proc)
            status2, _ = wd.equivalence(
                [("add", 0, 0, 0, 0)], [("shl", 0, 1, 0, 0)], [1], 1,
                None, 64, 1)
            self.assertEqual(status2, "TIMEOUT")
        self.assertFalse(wd.disabled)
        wd._kill()

    def test_crash_disables_watchdog_and_pipeline_falls_back(self):
        wd = self.smt.SmtWatchdog()
        liar = [sys.executable, "-c",
                "import json; print(json.dumps({'ready': True}), flush=True);"
                "import sys, json; "
                "print(json.dumps({'id': 1, 'status': 'WEIRD'}), flush=True); "
                "sys.stdin.readline()"]
        with mock.patch.object(wd, "_worker_cmd", return_value=liar):
            status, _ = wd.equivalence(
                [("add", 0, 0, 0, 0)], [("shl", 0, 1, 0, 0)], [1], 1,
                None, 64, 30)
        self.assertEqual(status, "CRASH")
        self.assertTrue(wd.disabled)
        wd._kill()

    @unittest.skipUnless(HAVE_BITWUZLA, "module Python Bitwuzla indisponible")
    def test_real_worker_is_a_persistent_process(self):
        status, _ = self.smt.symbolic_equiv_ir_status(
            [("add", 0, 0, 0, 0)], [("shl", 0, 1, 0, 0)], [1], 1,
            timeout_s=30)
        self.assertEqual(status, "UNSAT")
        wd = self.smt._get_watchdog()
        self.assertIsNotNone(wd)
        try:
            self.assertIsNotNone(wd.proc)
            first = wd.proc
            status, _ = self.smt.symbolic_equiv_ir_status(
                [("add", 0, 0, 0, 0)], [("shl", 0, 1, 0, 0)], [1], 1,
                timeout_s=30)
            self.assertEqual(status, "UNSAT")
            self.assertIs(wd.proc, first)
        finally:
            wd._kill()
            self.smt._WATCHDOG = None


if __name__ == "__main__":
    unittest.main()
