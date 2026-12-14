"""Diagnostic temporaire (P0 constdiv, deep recursion kernel).

Un seul cycle CI : pour chaque schéma qui échoue (urem simple d=5 w=64,
urem d=17 w=32, udiv increment d=7 w=64), teste des VARIANTES de faits
nat — sans les ponts `try rw` — pour localiser ce qui rend le terme de
preuve trop profond pour le kernel Lean. Fichier supprimé après diagnostic.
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


def _no_rw(lines):
    """Aplatit les faits, supprime les ponts `try rw`, termine par omega."""
    out = []
    for block in lines:
        for ln in block.splitlines():
            s = ln.strip()
            if s.startswith("try rw") or s.startswith("rw "):
                continue
            out.append(s)
    if not out or out[-1] != "omega":
        out.append("omega")
    return ["\n".join(out)]


def _drop(lines, *keys):
    """Variante : retire les lignes de have contenant l'une des clés."""
    out = []
    for block in lines:
        keep = []
        for ln in block.splitlines():
            if ln.strip().startswith("have") and any(k in ln for k in keys):
                continue
            keep.append(ln)
        out.append("\n".join(keep))
    return out


@unittest.skipUnless(HAVE_LEAN, "lean absent (PATH)")
class TestDiagDivVariants(unittest.TestCase):
    def _try(self, k, d, w, op, variants):
        spec = [(op, 0, 1, 0, 0)]
        res = const_div.synthesize(spec, [d], 1, width=w)
        self.assertIsNotNone(res)
        prog, csts, _ = res
        targ = prog_to_lean(spec, [d], 1, None, w)
        cand = prog_to_lean(prog, csts, 1, None, w)
        nfacts = const_div.lean_nat_facts(spec, [d], 1, w)
        msgs = []
        for tag, facts in variants:
            code = build_lean(f"v25diag_{k}", targ, cand, 1, width=w,
                              nat_facts=facts, nat_mode="nat")
            st, info, _dt = run_lean(code, f"aegis_v25diag_{k}.lean", 1,
                                     timeout=90)
            msgs.append(f"{tag}={st} : {str(info)[:300]}")
            if st == "OK":
                return True, msgs
        return False, msgs

    def test_diag_urem_d5_w64(self):
        nf = const_div.lean_nat_facts([("urem", 0, 1, 0, 0)], [5], 1, 64)
        e = _no_rw(nf)
        b = _drop(e, "hdm", "hsp")
        ok, msgs = self._try(0, 5, 64, "urem", [("E_no_rw", e), ("B_min", b)])
        self.assertTrue(ok, " || ".join(msgs))

    def test_diag_urem_d17_w32(self):
        nf = const_div.lean_nat_facts([("urem", 0, 1, 0, 0)], [17], 1, 32)
        e = _no_rw(nf)
        b = _drop(e, "hdm", "hsp")
        ok, msgs = self._try(1, 17, 32, "urem", [("E_no_rw", e), ("B_min", b)])
        self.assertTrue(ok, " || ".join(msgs))

    def test_diag_udiv_d7_w64(self):
        nf = const_div.lean_nat_facts([("udiv", 0, 1, 0, 0)], [7], 1, 64)
        g = _no_rw(nf)
        ok, msgs = self._try(2, 7, 64, "udiv", [("G_no_rw", g)])
        self.assertTrue(ok, " || ".join(msgs))


if __name__ == "__main__":
    unittest.main()
