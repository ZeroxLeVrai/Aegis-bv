"""Tests V21.2a — Known-Bits e-graph (opt-in) + Dataflow Slicing."""
import os
import random
import sys
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PKG = os.path.join(ROOT, "aegis_bv")
for _p in (PKG, ROOT):
    if _p not in sys.path:
        sys.path.insert(0, _p)

from ir import base_tests, parse_spec_ir, prog_on_tests  # noqa: E402
import egraph  # noqa: E402
import kb_analysis  # noqa: E402
import slicer  # noqa: E402


class TestKnownBits(unittest.TestCase):
    def test_fold_masked_constant_sound(self):
        g = egraph.EGraph(64)
        root = g.from_ir(parse_spec_ir("and:0,2;or:3,2"), [0, 0xFF], 1)
        # (x & 0xFF) | 0xFF  == 0xFF  (entièrement connu)
        kb_analysis.fold_known(g)
        kz, ko = kb_analysis.compute_kb(g)
        r = g.find(root)
        self.assertEqual((kz[r] | ko[r]), g.mask)
        self.assertEqual(ko[r], 0xFF)

    def test_fold_preserves_semantics(self):
        rng = random.Random(7)
        tests = [(rng.getrandbits(64), 0) for _ in range(64)]
        for text in ("and:0,2;or:3,2", "and:0,2;and:3,2"):
            prog = parse_spec_ir(text)
            consts = [0, 0xFF]
            g = egraph.EGraph(64)
            root = g.from_ir(prog, consts, 1)
            kb_analysis.fold_known(g)
            tree = egraph.extract(g, root)
            p2, c2 = egraph.tree_to_prog(tree, 1, 64)
            self.assertEqual(prog_on_tests(p2, c2, 1, tests),
                             prog_on_tests(prog, consts, 1, tests), msg=text)


class TestSlicer(unittest.TestCase):
    def test_reassemble_identity_semantics(self):
        rng = random.Random(11)
        spec = parse_spec_ir(
            "add:0,2;mul:4,3; xor:5,2; lshr:6,3; add:7,2; or:8,3")
        consts = [0, 1, 3]
        n = 1
        slices = slicer.slice_prog(spec, consts, n, max_ops=3)
        prog, c2 = slicer.reassemble(slices, consts, n)
        tests = list(base_tests(n)) + [(rng.getrandbits(64), 0) for _ in range(64)]
        self.assertEqual(prog_on_tests(prog, c2, n, tests),
                         prog_on_tests(spec, consts, n, tests))

    def test_slices_respect_arity(self):
        spec = parse_spec_ir("add:0,2;add:4,2;add:5,2;add:6,2")
        slices = slicer.slice_prog(spec, [0, 1], 1, max_ops=4)
        for s in slices:
            self.assertLessEqual(s["n_inputs"], 2)


if __name__ == "__main__":
    unittest.main()
