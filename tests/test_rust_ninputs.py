"""Test de non-régression 0.6.2 — le moteur Rust doit REFUSER proprement
n_inputs > 2 (INVALID_SPEC, fail-soft) au lieu de panicper « index out of
bounds ». Bug constaté en CI sur fnv1a_2 (3 entrées) après avoir relevé
MAX_INPUTS sans refactorer les tests du moteur (paires x/y partout).
"""

import os
import sys
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
AEGIS = os.path.join(ROOT, "aegis_bv")
for _p in (AEGIS, ROOT):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import engine  # noqa: E402


class TestRustNInputsLimit(unittest.TestCase):
    def test_run_engine_rejects_three_inputs_cleanly(self):
        """n_inputs=3 → (None, 0, 'INVALID_SPEC'), jamais d'exception ni
        de panic. L'étage Rust est ignoré en fail-soft par le pipeline."""
        prog = [("xor", 0, 1, 0, 0), ("mul", 4, 3, 0, 0),
                ("xor", 5, 2, 0, 0), ("mul", 6, 3, 0, 0)]
        prog_out, cost, status = engine.run_engine(
            prog, [0x100000001B3], 3, max_cost=6, timeout=30)
        self.assertIsNone(prog_out)
        self.assertEqual(cost, 0)
        self.assertEqual(status, "INVALID_SPEC")

    def test_run_engine_accepts_two_inputs(self):
        """n_inputs=2 reste supporté par le moteur Rust (si rustc dispo)."""
        import shutil
        if shutil.which("rustc") is None:
            self.skipTest("rustc requis")
        prog = [("add", 0, 2, 0, 0)]
        prog_out, _cost, status = engine.run_engine(
            prog, [1], 2, max_cost=2, timeout=60)
        self.assertIn(status, ("FOUND", "EXHAUSTED_NO_CANDIDATE",
                               "EXHAUSTED_WITH_HEURISTIC_DEDUP",
                               "BUDGET_EXHAUSTED", "TIMEOUT"))
        self.assertNotEqual(status, "INVALID_SPEC")
        self.assertNotEqual(status, "ERROR")


if __name__ == "__main__":
    unittest.main()
