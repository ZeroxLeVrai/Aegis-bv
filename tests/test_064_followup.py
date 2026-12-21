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
from ir import prog_cost, prog_on_tests_generic, validate_regs  # noqa: E402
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
