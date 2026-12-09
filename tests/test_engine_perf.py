"""Tests V17 — contrat de performance du moteur Aegis-Titan.

Vérifie que les optimisations (avortement précoce par lane, lanes actives,
table adaptative, pool persistant) préservent EXACTEMENT le contrat V15 :
  - tout FOUND est intégralement égal à la spec sur les 176 lanes (y compris
    le padding (0,0) et des points aléatoires) ;
  - les contre-exemples CEGIS transmis sont honorés ;
  - les statuts (budget, invalid, cap) sont inchangés ;
  - les petites recherches sont rapides (table adaptative) ;
  - à threads=1, la recherche est déterministe.
"""

import os
import random
import shutil
import sys
import time
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
AEGIS = os.path.join(ROOT, "aegis_bv")
for _p in (AEGIS, ROOT):
    if _p not in sys.path:
        sys.path.insert(0, _p)

from ir import MASK, base_tests, parse_spec_ir, prog_on_tests  # noqa: E402

HAVE_RUSTC = shutil.which("rustc") is not None


def _full_tests(n_inputs, n_random=200):
    tests = list(base_tests(n_inputs)) + [(0, 0)] * 160
    rng = random.Random(1234)
    for _ in range(n_random):
        x = rng.getrandbits(64)
        y = rng.getrandbits(64) if n_inputs == 2 else 0
        tests.append((x, y))
    return tests


@unittest.skipUnless(HAVE_RUSTC, "rustc indisponible")
class TestEnginePerfContract(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        import engine
        cls.engine = engine
        engine.compile_engine()

    def _assert_full_equal(self, spec, consts, n, prog):
        tests = _full_tests(n)
        got = prog_on_tests(prog, consts, n, tests)
        exp = prog_on_tests(spec, consts, n, tests)
        self.assertEqual(got, exp, msg="FOUND non égal sur les 176 lanes + aléatoire")

    def test_found_fully_equal_mul73(self):
        spec = parse_spec_ir("mul:0,4")
        prog, cost, status = self.engine.run_engine(
            spec, [0, 1, 3, 73], 1, max_cost=4, node_budget=40_000_000,
            threads=1)
        self.assertEqual(status, "FOUND")
        self.assertEqual(cost, 4)
        self._assert_full_equal(spec, [0, 1, 3, 73], 1, prog)

    def test_found_fully_equal_two_inputs(self):
        spec = parse_spec_ir("and:0,1;xor:0,1;lshr:5,3;add:4,6")
        prog, cost, status = self.engine.run_engine(
            spec, [0, 1], 2, max_cost=4, node_budget=40_000_000, threads=1)
        if prog is not None:
            self._assert_full_equal(spec, [0, 1], 2, prog)

    def test_demanded_found_fully_equal(self):
        # ((x+1) & 0xFF) : regs 0=x,1=0,2=1,3=255 ; add x,1 puis and 255.
        spec = parse_spec_ir("add:0,2;and:4,3")
        prog, cost, status = self.engine.run_engine(
            spec, [0, 1, 255], 1, max_cost=3, demanded=0xFF,
            node_budget=40_000_000, threads=1)
        if prog is not None:
            self._assert_full_equal(spec, [0, 1, 255], 1, prog)

    def test_cexs_honored(self):
        spec = parse_spec_ir("add:0,1")
        prog, cost, status = self.engine.run_engine(
            spec, [0, 1], 2, max_cost=2, cexs=[(5, 7), (100, 200)],
            node_budget=20_000_000, threads=1)
        self.assertEqual(status, "FOUND")
        got = prog_on_tests(prog, [0, 1], 2, [(5, 7), (100, 200)])
        self.assertEqual(got, [12, 300])

    def test_statuses_unchanged(self):
        prog, cost, status = self.engine.run_engine(
            parse_spec_ir("xor:0,1"), [0, 1], 2, max_cost=4, node_budget=0)
        self.assertIsNone(prog)
        self.assertEqual(status, "BUDGET_EXHAUSTED")
        prog, cost, status = self.engine.run_engine(
            parse_spec_ir("add:0,1"), [0, 1], 1, max_cost=251)
        self.assertIsNone(prog)
        self.assertEqual(status, "INVALID_SPEC")

    def test_small_budget_is_fast(self):
        t0 = time.time()
        prog, cost, status = self.engine.run_engine(
            parse_spec_ir("add:0,1;add:4,1"), [0, 1], 2, max_cost=4,
            node_budget=2000, threads=1)
        dt = time.time() - t0
        self.assertLess(dt, 10.0, msg="table adaptative : petite recherche rapide")
        self.assertIn(status, ("BUDGET_EXHAUSTED", "EXHAUSTED_NO_CANDIDATE",
                               "EXHAUSTED_WITH_HEURISTIC_DEDUP", "FOUND"))

    def test_deterministic_single_thread(self):
        spec = parse_spec_ir("mul:0,4")
        a = self.engine.run_engine(spec, [0, 1, 3, 73], 1, max_cost=4,
                                   node_budget=40_000_000, threads=1)
        b = self.engine.run_engine(spec, [0, 1, 3, 73], 1, max_cost=4,
                                   node_budget=40_000_000, threads=1)
        self.assertEqual(a, b)


if __name__ == "__main__":
    unittest.main()
