"""Régressions du follow-up 0.6.4, sans Lean ni Bitwuzla requis."""

import os
import shutil
import sys
import unittest
from unittest import mock

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
AEGIS = os.path.join(ROOT, "aegis_bv")
for _p in (AEGIS, ROOT):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import egraph  # noqa: E402
import lean_judge  # noqa: E402
import pipeline  # noqa: E402
from ir import (prog_cost, prog_on_tests_generic, prog_to_lean,  # noqa: E402
                validate_regs)
from upstream import reduce_polynomial_program  # noqa: E402


class TestLeanBounds064(unittest.TestCase):
    def test_bounds_cover_one_to_six_inputs(self):
        variables = ("x", "y", "z", "t", "u", "v")
        for arity in range(1, 7):
            with self.subTest(arity=arity):
                sig = lean_judge._lean_sig(arity, 64)
                text = lean_judge._nat_thm(
                    "t", sig, "c", "t", 64, arity, "x", None, mode="ring")
                bounds = [line.strip() for line in text.splitlines()
                          if "have hlt" in line]
                self.assertEqual(len(bounds), arity)
                for name in variables[:arity]:
                    self.assertTrue(any(
                        f"{name}.toNat < 2 ^ 64" in line for line in bounds))

    def test_batch_routes_linear_polynomial_to_ring(self):
        consts = [0, 1, 3, 5]
        spec = [("mul", 0, 5, 0, 0), ("mul", 1, 6, 0, 0),
                ("mul", 0, 6, 0, 0), ("mul", 1, 5, 0, 0),
                ("add", 7, 8, 0, 0), ("add", 9, 10, 0, 0),
                ("add", 11, 12, 0, 0), ("add", 13, 2, 0, 0)]
        reduced = reduce_polynomial_program(spec, consts, 3)
        self.assertIsNotNone(reduced)
        target = prog_to_lean(spec, consts, 3, None, 64)
        candidate = prog_to_lean(reduced[0], reduced[1], 3, None, 64)
        calls = []

        def fake_run(code, _path, _timeout, names):
            calls.append(code)
            return {name: ("OK", name, 0.0) for name in names}

        with mock.patch.object(lean_judge, "_run_batch_lean", fake_run):
            results, _code, _dt = lean_judge.certify_batch(
                [("poly3", target, candidate, 3)], "/tmp/poly3.lean")
        self.assertEqual(results["poly3"][0], "OK")
        self.assertEqual(len(calls), 1)
        self.assertIn("apply BitVec.eq_of_toNat_eq", calls[0])
        self.assertIn("have hlt3", calls[0])
        self.assertNotIn("<;> bv_decide", calls[0])
        self.assertFalse(lean_judge._needs_nat_proof("(x * y)", "(x * y)"))
        self.assertFalse(lean_judge._needs_nat_proof(
            "(x ^^^ y)", "(x * (3 : BitVec 64))"))


class TestPolynomialFactor064(unittest.TestCase):
    def test_equal_coefficients_are_factored_and_differentially_equal(self):
        consts = [0, 1, 3, 5]
        original = [("mul", 0, 5, 0, 0), ("mul", 1, 6, 0, 0),
                    ("mul", 0, 6, 0, 0), ("mul", 1, 5, 0, 0),
                    ("add", 7, 8, 0, 0), ("add", 9, 10, 0, 0),
                    ("add", 11, 12, 0, 0), ("add", 13, 2, 0, 0)]
        reduced = reduce_polynomial_program(original, consts, 3)
        self.assertIsNotNone(reduced)
        prog, new_consts, _report = reduced
        validate_regs(prog, new_consts, 3)
        self.assertEqual(prog_cost(prog), 7)
        tests = [(0, 0, 0), (1, 2, 3), (4, 5, 6),
                 ((1 << 64) - 1, 1, (1 << 64) - 2)]
        self.assertEqual(
            prog_on_tests_generic(original, consts, 3, tests, 64),
            prog_on_tests_generic(prog, new_consts, 3, tests, 64))

    def test_pipeline_chains_poly_to_constmul(self):
        consts = [0, 1, 3, 5]
        spec = [("mul", 0, 5, 0, 0), ("mul", 1, 6, 0, 0),
                ("mul", 0, 6, 0, 0), ("mul", 1, 5, 0, 0),
                ("add", 7, 8, 0, 0), ("add", 9, 10, 0, 0),
                ("add", 11, 12, 0, 0), ("add", 13, 2, 0, 0)]
        chained = ([("add", 0, 1, 0, 0), ("shl", 4, 3, 0, 3),
                    ("add", 2, 5, 0, 0)], [3], 3)

        def fake_optimize(prog, _consts, _n_inputs, **_kwargs):
            if len(prog) == 3 and any(p[0] == "mul" for p in prog):
                return chained
            return None

        with mock.patch.object(pipeline, "optimize_ir", fake_optimize), \
             mock.patch.object(pipeline.const_mul, "synthesize",
                               return_value=None), \
             mock.patch.object(pipeline.const_div, "synthesize",
                               return_value=None), \
             mock.patch("nonlin_synth.synthesize", return_value=None), \
             mock.patch.object(pipeline.engine, "compile_engine",
                               return_value=None), \
             mock.patch.object(pipeline.engine, "run_engine",
                               return_value=(None, 0,
                                             "EXHAUSTED_NO_CANDIDATE")), \
             mock.patch.object(pipeline, "synthesize_with_consts",
                               return_value=(None, None, None, "NO_SMT")), \
             mock.patch.object(pipeline, "verify_candidate",
                               return_value=(True, None)):
            result = pipeline.optimize(
                spec, consts, 3, use_cache=False, lean="defer", race=False,
                verbose=False, max_cost=30, smt_instrs=2)
        self.assertEqual(result["status"], "CANDIDATE")
        self.assertEqual(result["stage"], "constmul")
        self.assertEqual(result["cost"], 3)
        self.assertTrue(any(p[0] == "shl" for p in result["prog"]))
        self.assertEqual(result["targ_lean"],
                         prog_to_lean(spec, consts, 3, None, 64))


class TestUarchExtract064(unittest.TestCase):
    def _graph(self):
        graph = egraph.EGraph(width=64)
        x = graph.add(("var", 0))
        y = graph.add(("var", 1))
        add = graph.add(("add", x, y))
        mul = graph.add(("mul", x, y))
        root = graph.union(add, mul)
        return graph, root

    def test_uarch_weights_change_only_extraction_heuristic(self):
        graph, root = self._graph()
        default = egraph.extract_dag_exact(graph, root)
        self.assertEqual(default[0], "add")

        def inverted_latency(op, arch=None):
            return {"add": 10, "mul": 1}.get(op)

        with mock.patch("uarch_twin.op_uarch_latency",
                        side_effect=inverted_latency):
            weighted = egraph.extract_dag_exact(graph, root, uarch=True)
        self.assertEqual(weighted[0], "mul")
        self.assertEqual(weighted[1:], default[1:])

    def test_unknown_uarch_op_falls_back_to_abstract_cost(self):
        graph, root = self._graph()
        default = egraph.extract_dag_exact(graph, root)
        with mock.patch("uarch_twin.op_uarch_latency", return_value=None):
            fallback = egraph.extract_dag_exact(graph, root, uarch=True)
        self.assertEqual(fallback, default)

    @unittest.skipUnless(shutil.which("rustc"), "rustc absent")
    def test_rust_uarch_protocol(self):
        graph, root = self._graph()
        tree = egraph._run_extract_rust(graph, root, 4096, uarch=True)
        if tree is None:
            self.skipTest("kernel Rust non exécutable (fail-soft)")
        self.assertEqual(tree[0], "add")


if __name__ == "__main__":
    unittest.main()
