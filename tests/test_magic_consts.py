"""Tests V15 — constantes magiques LIBRES synthétisées par Bitwuzla.

Cas clé : la spec x*73 est exprimée SANS 73 dans le pool ((x<<6)+(x<<3)+x) ;
avec --free-consts 1 et une seule instruction, le SEUL programme possible
est `mul x, C_0` avec C_0 = 73 découvert par le solveur — puis re-prouvé
symboliquement sur x plein.
"""

import os
import shutil
import sys
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
AEGIS = os.path.join(ROOT, "aegis_bv")
for _p in (AEGIS, ROOT):
    if _p not in sys.path:
        sys.path.insert(0, _p)

from ir import parse_spec_ir, prog_on_tests, prog_cost  # noqa: E402

try:
    import bitwuzla  # noqa: F401
    from smt_synth import synthesize_with_consts, smt_synthesize, symbolic_equiv_ir
    HAVE_BZ = True
except Exception:
    HAVE_BZ = False


class TestFreeConstsAPI(unittest.TestCase):
    def test_old_api_is_three_tuple(self):
        if not HAVE_BZ:
            self.skipTest("bitwuzla indisponible")
        out = smt_synthesize(parse_spec_ir("add:0,0"), [0, 1], 1,
                             max_instrs=1, time_budget=30, verbose=False)
        self.assertEqual(len(out), 3)
        prog, cost, status = out
        self.assertIn(status, ("FOUND", "NO_CANDIDATE", "UNKNOWN", "TIMEOUT"))
        if prog is not None:
            self.assertEqual(cost, prog_cost(prog))


@unittest.skipUnless(HAVE_BZ, "bitwuzla indisponible")
class TestMagicDiscovery(unittest.TestCase):
    def test_multiplier_73_discovered_from_scratch(self):
        # (x<<6)+(x<<3)+x = x*73 ; pool SANS 73 → C_0 doit valoir 73.
        spec = parse_spec_ir("shl:0,3;shl:0,4;add:5,6;add:7,0")
        consts = [0, 1, 3, 6]  # registres : 0=x, 1=0, 2=1, 3=3, 4=6
        prog, cand_consts, cost, status = synthesize_with_consts(
            spec, consts, 1, max_instrs=1, time_budget=90,
            free_consts=1, verbose=False)
        self.assertEqual(status, "FOUND", msg="découverte libre échouée")
        self.assertEqual(len(prog), 1)
        self.assertEqual(prog[0][0], "mul")
        self.assertIn(73, cand_consts)
        self.assertEqual(len(cand_consts), len(consts) + 1)
        ok, cex = symbolic_equiv_ir(prog, spec, cand_consts, 1,
                                    spec_consts=consts, timeout_s=60)
        self.assertTrue(ok, msg=f"contre-exemple : {cex}")
        tests = [(x, 0) for x in (0, 1, 7, 255, 2**63, 2**64 - 1, 123456789)]
        got = prog_on_tests(prog, cand_consts, 1, tests)
        exp = [(x * 73) & ((1 << 64) - 1) for x, _ in tests]
        self.assertEqual(got, exp)

    def test_free_consts_zero_keeps_pool(self):
        spec = parse_spec_ir("add:0,0")
        prog, cand_consts, cost, status = synthesize_with_consts(
            spec, [0, 1], 1, max_instrs=1, time_budget=30, verbose=False)
        self.assertEqual(cand_consts, [0, 1])

    def test_two_free_consts_decoded_and_verified(self):
        # (x + 5) & 0xFF : pool sans 5 ni 255 → deux constantes libres.
        spec = parse_spec_ir("add:0,3;and:5,4")
        consts = [0, 1, 5, 255]  # 3=5, 4=255 (spec) ; le candidat peut réutiliser
        prog, cand_consts, cost, status = synthesize_with_consts(
            spec, consts, 1, max_instrs=2, time_budget=90,
            free_consts=2, verbose=False)
        self.assertEqual(len(cand_consts), len(consts) + 2)
        if prog is not None:
            ok, cex = symbolic_equiv_ir(prog, spec, cand_consts, 1,
                                        spec_consts=consts, timeout_s=60)
            self.assertTrue(ok, msg=f"contre-exemple : {cex}")


if __name__ == "__main__":
    unittest.main()
