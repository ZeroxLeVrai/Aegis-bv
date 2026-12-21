"""Tests 0.4.1 — aiguillage ring pur-arithmétique, fail-closed sorry,
borne inférieure exacte (Lower-Bound Early Exit) et cascade Anytime.

Contexte : sur ARM64, `--expr "((x ^ (x & (x - 1))) + (x * 7))"` était
aiguillée vers le juge ring (toNat + omega) alors que la spec mélange
xor/and — omega ne sait pas les résoudre, la tactique échoue et le
livrable n'était refusé qu'au garde final. Ces tests verrouillent :
  1. ring UNIQUEMENT si spec ET candidat sont 100 % arithmétiques ;
  2. run_lean/certify_batch ne rendent JAMAIS OK avec sorryAx ;
  3. la borne inférieure ⌈(k'-1)/2⌉ (entrées pertinentes prouvées) stoppe
     la recherche dès qu'un candidat l'atteint ;
  4. le budget Phase B Anytime (AEGIS_ANYTIME_BUDGET)."""

import os
import sys
import unittest
from unittest import mock

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
AEGIS = os.path.join(ROOT, "aegis_bv")
for _p in (AEGIS, ROOT):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import lean_judge  # noqa: E402
import pipeline  # noqa: E402
from frontend import parse_expr  # noqa: E402
from ir import prog_to_lean  # noqa: E402


class TestRingRoutingPureArithmetic(unittest.TestCase):
    def test_mixed_bitwise_not_ring(self):
        targ = "((x ^^^ (x &&& (x - (1 : BitVec 64)))) + (x * (7 : BitVec 64)))"
        cand = "((x - (x &&& (x - (1 : BitVec 64)))) * (7 : BitVec 64))"
        self.assertFalse(lean_judge._is_const_mul_pair(targ, cand))
        self.assertFalse(lean_judge._needs_nat_proof(targ, cand))

    def test_pure_arithmetic_still_ring(self):
        targ = "((x + (x <<<? 1)) + (x * (7 : BitVec 64)))".replace("<<<?", "<<<")
        cand = "(x * (7 : BitVec 64))".replace("*", "+")
        cand = "((x + x) + ((x + x) + (x + x)))"
        self.assertTrue(lean_judge._is_const_mul_pair(targ, cand))

    def test_build_lean_mixed_uses_bv_decide(self):
        prog, consts, n = parse_expr("((x ^ (x & (x - 1))) + (x * 7))")
        targ = prog_to_lean(prog, consts, n, None, 64)
        cprog, cconsts, _ = parse_expr("(x - (x & (x - 1)))")
        cand = prog_to_lean(cprog, cconsts, n, None, 64)
        self.assertFalse(lean_judge._needs_nat_proof(targ, cand))
        code = lean_judge.build_lean("aegis_subandxor", targ, cand, n,
                                     width=64)
        self.assertIn("bv_decide", code)
        self.assertNotIn("toNat_udiv", code)
        self.assertNotIn("eq_of_toNat_eq", code)

    def test_ring_failure_escalates_to_bv(self):
        """certify_batch : un échec ring est retenté en bv (fail-closed)."""
        calls = []

        def fake_run(code, path, timeout, names):
            calls.append(code)
            if len(calls) == 1:
                return {n: ("FAIL", "Lean returncode=1: boom", 0.0)
                        for n in names}
            return {n: ("OK", n, 0.0) for n in names}

        targ = "(x * (7 : BitVec 64))"
        cand = "((x + x) + x)"
        with mock.patch.object(lean_judge, "_run_batch_lean", fake_run):
            results, _code, _dt = lean_judge.certify_batch(
                [("m7", targ, cand, 1)], "/tmp/x.lean")
        self.assertEqual(results["m7"][0], "OK")
        self.assertEqual(len(calls), 2)
        self.assertIn("bv_decide", calls[1])


class TestSorryFailClosed(unittest.TestCase):
    def _fake_lean(self, rc, stdout="", stderr=""):
        return mock.Mock(returncode=rc, stdout=stdout, stderr=stderr)

    def test_run_lean_never_ok_with_sorry(self):
        with mock.patch("lean_judge._run_lean_process",
                        return_value=self._fake_lean(
                            0, "'t' depends on axioms: [sorryAx]", "")):
            st, info, _dt = lean_judge.run_lean("theorem t : True := trivial",
                                                "/tmp/t.lean")
        self.assertEqual(st, "FAIL")
        self.assertIn("sorry", info)

    def test_run_lean_never_ok_with_declaration_uses_sorry(self):
        with mock.patch("lean_judge._run_lean_process",
                        return_value=self._fake_lean(
                            0, "", "declaration uses 'sorry'")):
            st, _info, _dt = lean_judge.run_lean("x", "/tmp/t.lean")
        self.assertEqual(st, "FAIL")

    def test_batch_never_ok_with_declaration_uses_sorry(self):
        with mock.patch("lean_judge._run_lean_process",
                        return_value=self._fake_lean(
                            0, "'t' depends on axioms: []",
                            "declaration uses 'sorry'")):
            res = lean_judge._run_batch_lean("code", "/tmp/t.lean", 60, ["t"])
        self.assertEqual(res["t"][0], "FAIL")


class TestLowerBound(unittest.TestCase):
    def test_two_relevant_inputs_bound_1(self):
        prog, consts, n = parse_expr("(x + y)", arity=2)
        lb = pipeline._lower_bound_cost(prog, consts, n, 64)
        self.assertEqual(lb, 1)

    def test_self_canceling_input_not_relevant(self):
        """(x^x)+y ≡ y : y non exclu « entrée nue » → pas de plancher,
        coût 0 (y nu) reste possible — la borne reste SÛRE (0)."""
        prog, consts, n = parse_expr("((x ^ x) + y)", arity=2)
        lb = pipeline._lower_bound_cost(prog, consts, n, 64)
        self.assertEqual(lb, 0)

    def test_single_input_non_trivial_bound_1(self):
        """Fonction non constante, entrée prouvée ≠ entrée nue → coût ≥ 1."""
        prog, consts, n = parse_expr("((x ^ (x & (x - 1))) + (x * 7))")
        lb = pipeline._lower_bound_cost(prog, consts, n, 64)
        self.assertEqual(lb, 1)

    def test_constant_spec_bound_0(self):
        prog, consts, n = parse_expr("(x ^ x)")
        lb = pipeline._lower_bound_cost(prog, consts, n, 64)
        self.assertEqual(lb, 0)

    def test_four_relevant_inputs_coverage_bound(self):
        prog = [
            ("add", 0, 1, 0, 0),
            ("add", 2, 3, 0, 0),
            ("add", 4, 5, 0, 0),
        ]
        lb = pipeline._lower_bound_cost(prog, [], 4, 64)
        self.assertEqual(lb, 2)

    def test_adaptive_stops_at_lower_bound(self):
        plan = pipeline._adaptive_search_plan(
            [("add", 0, 1, 0, 0)], 64, True, 1, 0, 0, False,
            lower_bound=1)
        self.assertFalse(plan["do_rust"])
        self.assertFalse(plan["do_smt"])
        self.assertEqual(plan["optimality"], "proved_optimal_lower_bound")
        self.assertTrue(any(s.startswith("lower_bound_")
                            for s in plan["stopped"]))

    def test_adaptive_continues_above_lower_bound(self):
        plan = pipeline._adaptive_search_plan(
            [("add", 0, 1, 0, 0), ("add", 3, 0, 0, 0)], 64, True, 2, 1, 1,
            False, lower_bound=1)
        self.assertEqual(plan["optimality"], "unknown")


class TestAnytimeBudget(unittest.TestCase):
    def test_default_budget(self):
        with mock.patch.dict(os.environ, {}, clear=False):
            os.environ.pop("AEGIS_ANYTIME_BUDGET", None)
            self.assertEqual(pipeline._anytime_budget_s(), 2.0)

    def test_env_override_and_disable(self):
        with mock.patch.dict(os.environ, {"AEGIS_ANYTIME_BUDGET": "5"}):
            self.assertEqual(pipeline._anytime_budget_s(), 5.0)
        with mock.patch.dict(os.environ, {"AEGIS_ANYTIME_BUDGET": "0"}):
            self.assertEqual(pipeline._anytime_budget_s(), 0.0)
        with mock.patch.dict(os.environ, {"AEGIS_ANYTIME_BUDGET": "abc"}):
            self.assertEqual(pipeline._anytime_budget_s(), 2.0)

    def test_override_param_primes(self):
        self.assertEqual(pipeline._anytime_budget_s(0), 0.0)
        self.assertEqual(pipeline._anytime_budget_s(7), 7.0)
        with mock.patch.dict(os.environ, {"AEGIS_ANYTIME_BUDGET": "9"}):
            self.assertEqual(pipeline._anytime_budget_s(0), 0.0)

    def test_anytime_cap_without_stage0_candidate(self):
        """Sans candidat d'étage 0 aussi, le passage Rust est borné (défaut)."""
        captured = {}

        def fake_run_engine(*args, **kwargs):
            captured["timeout"] = kwargs.get("timeout")
            return (None, 0, "TIMEOUT")

        prog, consts, n = parse_expr("(x ^ (x - 1))")
        with mock.patch.object(pipeline.engine, "run_engine",
                               fake_run_engine), \
                mock.patch.object(pipeline.engine, "compile_engine",
                                  lambda: None), \
                mock.patch.dict(os.environ, {"AEGIS_ANYTIME_BUDGET": "1.5"}):
            pipeline.optimize(prog, consts, n, name="t_anytime_nocand",
                              lean="defer", use_cache=False, verbose=False)
        self.assertEqual(captured.get("timeout"), 1.5)

    def test_fast_mode_keeps_full_timeout(self):
        """--fast (opt-in) sans gain d'étage 0 : budget Rust inchangé."""
        captured = {}

        def fake_run_engine(*args, **kwargs):
            captured["timeout"] = kwargs.get("timeout")
            return (None, 0, "TIMEOUT")

        prog, consts, n = parse_expr("(x ^ (x - 1))")
        with mock.patch.object(pipeline.engine, "run_engine",
                               fake_run_engine), \
                mock.patch.object(pipeline.engine, "compile_engine",
                                  lambda: None):
            pipeline.optimize(prog, consts, n, name="t_fast_full",
                              lean="defer", use_cache=False, verbose=False,
                              fast=True)
        self.assertEqual(captured.get("timeout"), 600)

    def test_cli_default_is_anytime_not_fast(self):
        import inspect
        import cli
        src = inspect.getsource(cli)
        self.assertIn("fast=bool(args.fast)", src)
        self.assertIn("anytime_budget=(0 if args.exhaustive else None)", src)

    def test_rust_job_phase_b_capped(self):
        """Le budget anytime borne le timeout Rust en Phase B (C connu)."""
        captured = {}

        def fake_run_engine(*args, **kwargs):
            captured["timeout"] = kwargs.get("timeout")
            captured["max_cost"] = args[4] if len(args) > 4 else kwargs.get("max_cost")
            return (None, 0, "TIMEOUT")

        prog, consts, n = parse_expr("(x * 3)")
        with mock.patch.object(pipeline.const_mul, "synthesize",
                               return_value=None), \
                mock.patch.object(pipeline.engine, "run_engine",
                               fake_run_engine), \
                mock.patch.object(pipeline.engine, "compile_engine",
                                  lambda: None), \
                mock.patch.dict(os.environ, {"AEGIS_ANYTIME_BUDGET": "1.5"}):
            res = pipeline.optimize(prog, consts, n, name="t_anytime",
                                    lean="defer", use_cache=False,
                                    verbose=False)
        self.assertEqual(captured["timeout"], 1.5)
        self.assertIn(res["status"], ("CANDIDATE", "FAILED"))


class TestColabPipFallback(unittest.TestCase):
    def test_break_system_packages_fallback_present(self):
        import inspect
        import colab_setup
        src = inspect.getsource(colab_setup)
        self.assertIn("--break-system-packages", src)
        self.assertIn("bitwuzla==0.11.1", src)


if __name__ == "__main__":
    unittest.main()
