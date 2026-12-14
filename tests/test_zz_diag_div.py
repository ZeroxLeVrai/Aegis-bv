"""Diagnostic temporaire (P0 constdiv : urem résiduel + div_2 trace).

urem (div_1/3/5/7) : nouveau schéma hst0 → rw hQ → omega résiduel. Sonde
T1 vérifie que l'omega du RÉSIDUEL exact passe le kernel. div_2 (d=7,
schéma à sub) : trace_state du but post-simp pour caler les faits.
Supprimé après diagnostic.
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

    def test_urem_d5_nat_integration(self):
        """Intégration : build_lean nat avec le nouveau schéma de faits."""
        spec = [("urem", 0, 1, 0, 0)]
        res = const_div.synthesize(spec, [5], 1, width=64)
        self.assertIsNotNone(res)
        prog, csts, _ = res
        targ = prog_to_lean(spec, [5], 1, None, 64)
        cand = prog_to_lean(prog, csts, 1, None, 64)
        nfacts = const_div.lean_nat_facts(spec, [5], 1, 64)
        code = build_lean("v25diag4", targ, cand, 1, width=64,
                          nat_facts=nfacts, nat_mode="nat")
        st, info, _dt = run_lean(code, "aegis_v25diag4.lean", 1, timeout=120)
        self.assertEqual(st, "OK", msg=f"nat={st} : {str(info)[:1500]}")


@unittest.skipUnless(HAVE_LEAN, "lean absent (PATH)")
class TestDiagDiv2Trace(unittest.TestCase):
    def test_trace_post_simp_goal_d7(self):
        """trace_state après la chaîne simp (div_2, udiv d=7 w=64)."""
        spec = [("udiv", 0, 1, 0, 0)]
        res = const_div.synthesize(spec, [7], 1, width=64)
        prog, csts, _ = res
        targ = prog_to_lean(spec, [7], 1, None, 64)
        cand = prog_to_lean(prog, csts, 1, None, 64)
        code = build_lean("v25diag5", targ, cand, 1, width=64, nat_facts=[],
                          nat_mode="nat")
        lines = code.splitlines()
        out = []
        for ln in lines:
            out.append(ln)
            if ln.strip().startswith("try simp only [Nat.shiftRight_eq_div_pow"):
                out.append("  all_goals")
                out.append("    trace_state")
                out.append("    omega")
                break
        code2 = "\n".join(out) + "\n"
        st, info, _dt = run_lean(code2, "aegis_v25diag5.lean", 1, timeout=120)
        self.fail(f"status={st} info={str(info)[:5000]}")


if __name__ == "__main__":
    unittest.main()
