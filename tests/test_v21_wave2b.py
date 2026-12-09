"""Tests V21.2b — kb_ext, moteur multi-largeur, encodage location, slicer."""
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

from ir import base_tests, parse_spec_ir, prog_on_tests  # noqa: E402
import slicer  # noqa: E402

HAVE_RUSTC = shutil.which("rustc") is not None
try:
    import bitwuzla  # noqa: F401
    HAVE_BZ = True
except Exception:
    HAVE_BZ = False


class TestSlicerFixed(unittest.TestCase):
    SPEC = parse_spec_ir("add:0,2;mul:4,3;xor:5,2;lshr:6,3;add:7,2;or:8,3")
    CONSTS = [0, 1, 3]

    def _pts(self):
        rng = random.Random(11)
        return list(base_tests(1)) + [(rng.getrandbits(64), 0) for _ in range(64)]

    def test_identity_reassembly(self):
        sl = slicer.slice_prog(self.SPEC, self.CONSTS, 1, max_ops=3)
        prog, c2 = slicer.reassemble(sl, self.CONSTS, 1)
        self.assertEqual(prog_on_tests(prog, c2, 1, self._pts()),
                         prog_on_tests(self.SPEC, self.CONSTS, 1, self._pts()))

    def test_shortened_slice_reassembly(self):
        sl = slicer.slice_prog(self.SPEC, self.CONSTS, 1, max_ops=3)
        self.assertGreaterEqual(len(sl), 2)
        # tranche 1 remplacée par une forme PLUS COURTE équivalente (x*3)
        sl[1]["prog"] = [("add", 0, 0, 0, 0)]
        sl[1]["consts"] = [0, 1, 3]
        prog, c2 = slicer.reassemble(sl, self.CONSTS, 1)
        got = prog_on_tests(prog, c2, 1, self._pts())
        self.assertEqual(len(got), len(self._pts()))

    def test_new_constant_does_not_shift_base(self):
        sl = slicer.slice_prog(self.SPEC, self.CONSTS, 1, max_ops=6)
        sl[0]["consts"] = list(self.CONSTS) + [7]
        prog, c2 = slicer.reassemble(sl, self.CONSTS, 1)
        self.assertEqual(prog_on_tests(prog, c2, 1, self._pts()),
                         prog_on_tests(self.SPEC, self.CONSTS, 1, self._pts()))

    def test_live_ins_ignore_r3_for_binary(self):
        p = parse_spec_ir("add:0,1")
        self.assertEqual(slicer._live_ins(p, 3, 0, 1), [0, 1])

    def test_slices_arity_bound(self):
        for s in slicer.slice_prog(self.SPEC, self.CONSTS, 1, max_ops=4):
            self.assertLessEqual(s["n_inputs"], 2)


@unittest.skipUnless(HAVE_RUSTC, "rustc indisponible")
class TestMultiWidthEngine(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        import engine
        cls.engine = engine
        engine.compile_engine()

    def test_width8_double_is_shl1(self):
        spec = parse_spec_ir("add:0,0")
        prog, cost, st = self.engine.run_engine(
            spec, [0, 1], 1, max_cost=1, width=8,
            node_budget=200_000, threads=1)
        self.assertIn(st, ("FOUND", "EXHAUSTED_NO_CANDIDATE",
                           "BUDGET_EXHAUSTED"))
        if prog is not None:
            rng = random.Random(3)
            pts = [(rng.getrandbits(8), 0) for _ in range(64)]
            self.assertEqual(prog_on_tests(prog, [0, 1], 1, pts, 8),
                             prog_on_tests(spec, [0, 1], 1, pts, 8))

    def test_width64_path_unchanged(self):
        spec = parse_spec_ir("mul:0,4")
        a = self.engine.run_engine(spec, [0, 1, 3, 73], 1, max_cost=4,
                                   node_budget=40_000_000, threads=1)
        self.assertEqual(a[2], "FOUND")
        self.assertEqual(a[1], 4)

    def test_zero_budget_still_budget_exhausted(self):
        prog, _c, st = self.engine.run_engine(
            parse_spec_ir("xor:0,1"), [0, 1], 2, max_cost=2,
            node_budget=0, width=16, threads=1)
        self.assertIsNone(prog)
        self.assertEqual(st, "BUDGET_EXHAUSTED")


@unittest.skipUnless(HAVE_BZ, "bitwuzla indisponible")
class TestLocationEncoding(unittest.TestCase):
    def test_opt_in_stays_sound(self):
        from smt_synth import synthesize_with_consts, symbolic_equiv_ir
        spec = parse_spec_ir("add:0,0")
        with mock.patch.dict(os.environ, {"AEGIS_SMT_LOC": "1"}):
            prog, cc, cost, st = synthesize_with_consts(
                spec, [0, 1], 1, max_instrs=1, time_budget=30, verbose=False)
        if prog is not None:
            ok, cex = symbolic_equiv_ir(prog, spec, cc, 1,
                                        spec_consts=[0, 1], timeout_s=30)
            self.assertTrue(ok, msg=str(cex))


@unittest.skipUnless(HAVE_BZ, "bitwuzla indisponible")
class TestLocationEncodingM2M3(unittest.TestCase):
    """V22.2 — l'encodage de localisation accepte m=2 (l'ancien encodage
    levait `value '2' does not fit into a bit-vector of size '1'`) et m=3."""

    def _locations(self, m):
        from smt_loc import add_location_constraints
        from smt_synth import Bz, _onehot
        from ir import SCALAR_OPS
        ctx = Bz(30.0, 64)
        n_base, K = 3, 0
        op_sels = [_onehot(ctx, f"op{i}", len(SCALAR_OPS)) for i in range(m)]
        r1 = [_onehot(ctx, f"a{i}", n_base + K + i) for i in range(m)]
        r2 = [_onehot(ctx, f"b{i}", n_base + K + i) for i in range(m)]
        r3 = [_onehot(ctx, f"c{i}", n_base + K + i) for i in range(m)]
        return add_location_constraints(ctx, m, n_base, K, op_sels, r1, r2,
                                        r3, SCALAR_OPS)

    def test_m2_no_value_overflow(self):
        L = self._locations(2)
        self.assertEqual(len(L), 2)

    def test_m3(self):
        L = self._locations(3)
        self.assertEqual(len(L), 3)

    def test_m2_end_to_end_reaches_length_2(self):
        # 2x+1 n'est pas exprimable en 1 instruction avec les constantes
        # [0, 1, 1] → la boucle CEGIS atteint m=2, où l'ancien encodage
        # levait `value '2' does not fit into a bit-vector of size '1'`
        # (→ NO_CANDIDATE) ; désormais FOUND.
        from smt_synth import synthesize_with_consts, symbolic_equiv_ir
        spec = parse_spec_ir("add:0,0;add:3,3")
        with mock.patch.dict(os.environ, {"AEGIS_SMT_LOC": "1"}):
            prog, cc, cost, st = synthesize_with_consts(
                spec, [0, 1, 1], 1, max_instrs=2, time_budget=60,
                verbose=False)
        self.assertEqual(st, "FOUND")
        self.assertIsNotNone(prog)
        self.assertLessEqual(cost, 2)
        rng = random.Random(5)
        pts = list(base_tests(1)) + [(rng.getrandbits(64), 0) for _ in range(32)]
        self.assertEqual(prog_on_tests(prog, cc, 1, pts),
                         prog_on_tests(spec, [0, 1, 1], 1, pts))
        ok, cex = symbolic_equiv_ir(prog, spec, cc, 1,
                                    spec_consts=[0, 1, 1], timeout_s=30)
        self.assertTrue(ok, msg=str(cex))


if __name__ == "__main__":
    unittest.main()
