import os
import sys
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
AEGIS = os.path.join(ROOT, "aegis_bv")
for _p in (AEGIS, ROOT):
    if _p not in sys.path:
        sys.path.insert(0, _p)

from egraph import EGraph, extract, saturate, tree_to_prog  # noqa: E402
from ir import prog_on_tests  # noqa: E402


class TestACHashConsing(unittest.TestCase):
    def test_add_permutations_share_one_class(self):
        g = EGraph(64)
        values = [g.add(("var", i)) for i in range(3)]
        terms = []
        for perm in ((0, 1, 2), (0, 2, 1), (1, 0, 2),
                     (1, 2, 0), (2, 0, 1), (2, 1, 0)):
            a, b, c = (values[i] for i in perm)
            terms.append(g.add(("add", g.add(("add", a, b)), c)))
        self.assertEqual(len({g.find(term) for term in terms}), 1)
        self.assertLess(g.n, 10)

    def test_existing_classes_merge_after_rebuild(self):
        g = EGraph(64)
        x, y, u, v, z = (g.add(("var", i)) for i in range(5))
        left_inner = g.add(("add", x, y))
        alternate_inner = g.add(("add", u, v))
        g.union(left_inner, alternate_inner)
        left = g.add(("add", left_inner, z))
        right_inner = g.add(("add", y, z))
        right = g.add(("add", x, right_inner))
        self.assertNotEqual(g.find(left), g.find(right))
        g.union(x, u)
        g.union(y, v)
        saturate(g, max_rounds=4, semantic=False)
        self.assertEqual(g.find(left), g.find(right))

    def test_non_associative_ops_do_not_share(self):
        for op in ("sub", "mulhu"):
            g = EGraph(64)
            x, y, z = (g.add(("var", i)) for i in range(3))
            left = g.add((op, g.add((op, x, y)), z))
            right = g.add((op, x, g.add((op, y, z))))
            self.assertNotEqual(g.find(left), g.find(right), op)

    def test_extracted_ac_forms_preserve_values(self):
        values = [(0, 0, 0), (1, 2, 3), (7, 11, 13),
                  ((1 << 64) - 1, 1, 2), (0x0123456789ABCDEF, 0xFEDCBA98, 5)]
        for op in ("add", "mul", "xor", "and", "or"):
            g = EGraph(64)
            x, y, z = (g.add(("var", i)) for i in range(3))
            left = g.add((op, g.add((op, x, y)), z))
            right = g.add((op, x, g.add((op, y, z))))
            self.assertEqual(g.find(left), g.find(right), op)
            original = [(op, 0, 1, 0), (op, 3, 2, 0)]
            extracted_prog, extracted_consts = tree_to_prog(extract(g, left), 3)
            expected = [prog_on_tests(original, [], 3, [value])[0]
                        for value in values]
            actual = [prog_on_tests(extracted_prog, extracted_consts, 3, [value])[0]
                      for value in values]
            self.assertEqual(actual, expected, op)


if __name__ == "__main__":
    unittest.main()
