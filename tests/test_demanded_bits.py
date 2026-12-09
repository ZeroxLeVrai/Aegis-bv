"""Tests V15 — analyse Demanded-Bits (souper) : masque observable, transferts
arrière sonores, garde du moteur Rust, rejet max_cost > 250."""

import os
import random
import shutil
import sys
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
AEGIS = os.path.join(ROOT, "aegis_bv")
for _p in (AEGIS, ROOT):
    if _p not in sys.path:
        sys.path.insert(0, _p)

from ir import (MASK, parse_spec_ir, prog_demanded_bits, prog_demanded_masks,
                prog_on_tests, smear_down)  # noqa: E402
from frontend import parse_expr  # noqa: E402

HAVE_RUSTC = shutil.which("rustc") is not None
try:
    import bitwuzla  # noqa: F401
    from smt_synth import symbolic_equiv_ir
    HAVE_BZ = True
except Exception:
    HAVE_BZ = False


class TestObservableMask(unittest.TestCase):
    def test_trailing_and_0xff(self):
        prog, consts, n = parse_expr("((x + 1) & 0xFF)", 1)
        self.assertEqual(prog_demanded_bits(prog, consts, n), 0xFF)

    def test_plain_add_full_mask(self):
        self.assertEqual(prog_demanded_bits(parse_spec_ir("add:0,1"),
                                            [0, 1], 1), MASK)

    def test_shifted_byte_mask(self):
        prog, consts, n = parse_expr("((x & 0xFF) << 8)", 1)
        self.assertEqual(prog_demanded_bits(prog, consts, n), 0xFF00)

    def test_empty_prog_full_mask(self):
        self.assertEqual(prog_demanded_bits([], [0, 1], 1), MASK)

    def test_mask_covers_all_outputs(self):
        """Propriété de la garde : tout bit hors masque est prouvé zéro —
        vérifié sur la sortie réelle pour des specs masquées."""
        rng = random.Random(5)
        for text in ("((x * 3) & 0xFF)", "((x ^ (x >> 4)) & 0xFFFF)",
                     "((x & 0xF0F0) << 4)"):
            prog, consts, n = parse_expr(text, 1)
            d = prog_demanded_bits(prog, consts, n)
            tests = [(rng.getrandbits(64), 0) for _ in range(500)]
            for v in prog_on_tests(prog, consts, n, tests):
                self.assertEqual(v & ~d & MASK, 0, msg=text)


class TestBackwardTransfers(unittest.TestCase):
    def test_root_demands_everything(self):
        prog, consts, n = parse_expr("((x + 1) & 0xFF)", 1)
        dm = prog_demanded_masks(prog, consts, n)
        self.assertEqual(dm[-1], MASK)

    def test_and_const_transfer(self):
        prog, consts, n = parse_expr("((x + 1) & 0xFF)", 1)
        dm = prog_demanded_masks(prog, consts, n)
        n_base = n + len(consts)
        self.assertEqual(dm[n_base], 0xFF)  # entrée du and final

    def test_smear_covers_low_bits(self):
        self.assertEqual(smear_down(1 << 40), (1 << 41) - 1)
        self.assertEqual(smear_down(0), 0)

    def test_lshr_transfer(self):
        prog, consts, n = parse_expr("(x >> 8)", 1)
        dm = prog_demanded_masks(prog, consts, n)
        # Transfert arrière : l'OPÉRENDE du lshr ne doit demander que les
        # bits hauts (les 8 bits bas de x sont perdus par le décalage).
        self.assertEqual(dm[prog[-1][1]], (MASK << 8) & MASK)


@unittest.skipUnless(HAVE_RUSTC, "rustc indisponible")
class TestEngineDemanded(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        import engine
        cls.engine = engine
        engine.compile_engine()

    def test_max_cost_over_250_rejected(self):
        prog, cost, status = self.engine.run_engine(
            parse_spec_ir("add:0,1"), [0, 1], 1, max_cost=251)
        self.assertIsNone(prog)
        self.assertEqual(status, "INVALID_SPEC")

    def test_masked_candidate_is_fully_equivalent(self):
        spec, consts, n = parse_expr("((x + 1) & 0xFF)", 1)
        prog, cost, status = self.engine.run_engine(
            spec, consts, n, max_cost=2, demanded=0xFF,
            node_budget=2_000_000, timeout=120)
        self.assertIn(status, ("FOUND", "EXHAUSTED_NO_CANDIDATE",
                               "EXHAUSTED_WITH_HEURISTIC_DEDUP",
                               "BUDGET_EXHAUSTED", "TIMEOUT"))
        if prog is not None and HAVE_BZ:
            ok, cex = symbolic_equiv_ir(prog, spec, consts, n, timeout_s=60)
            self.assertTrue(ok, msg=f"égalité masquée ≠ pleine : {cex}")

    def test_demanded_zero_auto_extends_soundly(self):
        spec, consts, n = parse_expr("((x + 1) & 0xFF)", 1)
        prog, cost, status = self.engine.run_engine(
            spec, consts, n, max_cost=2, demanded=0,
            node_budget=2_000_000, timeout=120)
        if prog is not None and HAVE_BZ:
            ok, cex = symbolic_equiv_ir(prog, spec, consts, n, timeout_s=60)
            self.assertTrue(ok, msg=f"auto-extension non sonore : {cex}")


if __name__ == "__main__":
    unittest.main()
