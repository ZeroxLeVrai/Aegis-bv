"""Diagnostic temporaire (P0 constdiv : deep recursion kernel du théorème
principal).

Sonde T1 : le résiduel exact post-rw passe en omega+kernel avec le
contexte minimal {hlt, hdm} (CI 49413889011 : OK). Les 4 tests
d'intégration vérifient que le schéma corrigé (faits externalisés en
aux-théorèmes dans les 2 modes, purge `try clear` avant le omega final)
reproduit ce contexte minimal dans le théorème principal. Supprimé après
diagnostic.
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

import const_div  # noqa: E402
from ir import prog_to_lean  # noqa: E402
from lean_judge import build_lean, run_lean  # noqa: E402

HAVE_LEAN = shutil.which("lean") is not None


@unittest.skipUnless(HAVE_LEAN, "lean absent (PATH)")
class TestDiagUremResidual(unittest.TestCase):
    def test_residual_omega_kernel_ok(self):
        """T1 : omega sur le résiduel exact post-rw (urem d=5 w=64)."""
        code = (
            "theorem t1 (x : BitVec 64) (hlt : x.toNat < 2 ^ 64)\n"
            "    (hdm : 5 * (x.toNat / 5) + x.toNat % 5 = x.toNat) :\n"
            "    (x.toNat + x.toNat / 5 * 18446744073709551611 %\n"
            "      18446744073709551616) % 18446744073709551616 =\n"
            "    x.toNat % 5 := by omega\n"
            "#print axioms t1\n")
        st, info, _dt = run_lean(code, "aegis_diag_t1.lean", 1, timeout=120)
        self.assertEqual(st, "OK", msg=f"t1={st} : {str(info)[:1200]}")


@unittest.skipUnless(HAVE_LEAN, "lean absent (PATH)")
class TestDiagConstdivIntegration(unittest.TestCase):
    def _check(self, op, d, mode, tag):
        spec = [(op, 0, 1, 0, 0)]
        prog, csts, _ = const_div.synthesize(spec, [d], 1, width=64)
        targ = prog_to_lean(spec, [d], 1, None, 64)
        cand = prog_to_lean(prog, csts, 1, None, 64)
        nf = const_div.lean_nat_facts(spec, [d], 1, 64)
        code = build_lean("v25diag6", targ, cand, 1, width=64,
                          nat_facts=nf, nat_mode=mode)
        st, info, _dt = run_lean(code, "aegis_v25diag6.lean", 1, timeout=120)
        self.assertEqual(st, "OK", msg=f"{tag}={st} : {str(info)[:1500]}")

    def test_urem_d5_nat(self):
        self._check("urem", 5, "nat", "urem5-nat")

    def test_urem_d5_split(self):
        self._check("urem", 5, "split", "urem5-split")

    def test_udiv_d7_nat(self):
        self._check("udiv", 7, "nat", "udiv7-nat")

    def test_udiv_d7_split(self):
        self._check("udiv", 7, "split", "udiv7-split")


if __name__ == "__main__":
    unittest.main()
