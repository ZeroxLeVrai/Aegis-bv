import os
import shutil
import sys
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
AEGIS = os.path.join(ROOT, "aegis_bv")
for _p in (AEGIS, ROOT):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import egraph  # noqa: E402
import uarch_twin  # noqa: E402


class TestUarchShiftAddFusion(unittest.TestCase):
    def tearDown(self):
        egraph._stop_extract_worker()

    def _graph(self, amount=1, multiple_uses=False):
        g = egraph.EGraph(64)
        x = g.add(("var", 0))
        y = g.add(("var", 1))
        z = g.add(("var", 2))
        amount_c = g.add(("const", amount))
        shift = g.add(("shl", x, amount_c))
        root = g.add(("add", shift, y))
        if multiple_uses:
            g.add(("xor", shift, z))
        add_node = next(e for e in g.classes[g.find(root)] if e[0] == "add")
        return g, root, add_node

    def test_single_use_shift_add_gets_fused_cost(self):
        for amount in (1, 2, 3):
            g, _root, add_node = self._graph(amount)
            costs = egraph._uarch_costs(g)
            self.assertIn(add_node, costs)
            self.assertEqual(costs[add_node] + costs["shl"],
                             uarch_twin.op_uarch_latency("lea"))

    def test_multiple_uses_keep_separate_cost(self):
        g, _root, add_node = self._graph(multiple_uses=True)
        costs = egraph._uarch_costs(g)
        self.assertNotIn(add_node, costs)
        self.assertEqual(egraph._uarch_node_cost(add_node, costs), costs["add"])

    def test_large_shift_keeps_separate_cost(self):
        g, _root, add_node = self._graph(amount=4)
        costs = egraph._uarch_costs(g)
        self.assertNotIn(add_node, costs)

    @unittest.skipUnless(shutil.which("rustc"), "rustc absent")
    def test_python_and_rust_uarch_extraction_match(self):
        g, root, _add_node = self._graph()
        costs = egraph._uarch_costs(g)
        python_tree = egraph._extract_dag_exact_py(g, root, uarch_costs=costs)
        rust_tree = egraph._run_extract_rust(g, root, 4096, uarch=True)
        if rust_tree is None:
            if os.environ.get("AEGIS_RISCV_PREBUILT"):
                self.fail("prebuilt RISC-V uarch extraction kernel failed")
            self.skipTest("kernel Rust non exécutable (fail-soft)")
        self.assertEqual(rust_tree, python_tree)


if __name__ == "__main__":
    unittest.main()
