"""Diagnostic temporaire (P0 constdiv div_2 : udiv d=7, schéma à sub).

Le schéma urem simple est corrigé (plus de ponts `try rw`). Reste div_2
(d=7, udiv, candidat avec soustraction + let) : « kernel deep recursion ».
Ce fichier teste en un cycle CI : (a) sonde toNat_sub terme vs simp,
(b) candidat sans `let` (temps inlinés), (c) faits sans `try rw [hQ]`.
Supprimé après diagnostic.
"""

import os
import re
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
from lean_judge import (LEAN_HEADER_NAT, _NAT_SIMP_BV, _NAT_SIMP_NAT,
                        build_lean, run_lean)  # noqa: E402

HAVE_LEAN = shutil.which("lean") is not None


@unittest.skipUnless(HAVE_LEAN, "lean absent (PATH)")
class TestDiagUremTrace(unittest.TestCase):
    def test_trace_post_simp_goal(self):
        """trace_state après la chaîne simp : récupère le but EXACT
        post-simp (div_1, urem d=5 w=64) depuis la sortie Lean CI."""
        from lean_judge import build_lean as bl
        import const_div as cd
        spec = [("urem", 0, 1, 0, 0)]
        res = cd.synthesize(spec, [5], 1, width=64)
        prog, csts, _ = res
        targ = prog_to_lean(spec, [5], 1, None, 64)
        cand = prog_to_lean(prog, csts, 1, None, 64)
        # réutilise la structure de _nat_thm mais termine par trace_state
        code = bl("v25diag3", targ, cand, 1, width=64, nat_facts=[],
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
        st, info, _dt = run_lean(code2, "aegis_v25diag3.lean", 1, timeout=120)
        self.fail(f"status={st} info={str(info)[:4000]}")


def _inline_lets(cand):
    """Remplace `let tN := (EXPR); ` par la substitution de tN inline."""
    lets = re.findall(r"let (t\d+) := \((.*?)\); ", cand)
    if not lets:
        return cand
    body = cand
    for name, expr in lets:
        body = body.replace(f"let {name} := ({expr}); ", "")
    for name, expr in reversed(lets):
        body = re.sub(rf"\b{name}\b", f"({expr})", body)
    return body


def _drop_rw(lines, key):
    out = []
    for block in lines:
        keep = []
        prev_have = None
        for ln in block.splitlines():
            s = ln.strip()
            if s == f"try rw [{key}]":
                continue
            keep.append(ln)
        out.append("\n".join(keep))
    return out


@unittest.skipUnless(HAVE_LEAN, "lean absent (PATH)")
class TestDiagDiv2(unittest.TestCase):
    def _run(self, code, path, timeout=90):
        st, info, _dt = run_lean(code, path, 1, timeout=timeout)
        return st, str(info)[:400]

    def test_probe_toNat_sub_term_vs_simp(self):
        t0 = ("(BitVec.ofNat 64 (x.toNat * 2635249153387078803"
              " / 18446744073709551616))")
        term = (LEAN_HEADER_NAT + "\n"
                "theorem psub2 (x : BitVec 64) (t0 : BitVec 64) :\n"
                "    (x - t0).toNat = (x.toNat - t0.toNat) % 2 ^ 64 :="
                " BitVec.toNat_sub x t0\n"
                "#print axioms psub2\n")
        simp = (LEAN_HEADER_NAT + "\n"
                "theorem psub1 (x : BitVec 64) (t0 : BitVec 64) :\n"
                "    (x - t0).toNat = (x.toNat - t0.toNat) % 2 ^ 64 := by\n"
                "  simp only [BitVec.toNat_sub]\n"
                "#print axioms psub1\n")
        st_t, info_t = self._run(term, "aegis_diag_psub2.lean")
        st_s, info_s = self._run(simp, "aegis_diag_psub1.lean")
        self.assertTrue(st_t == "OK" or st_s == "OK",
                        f"term={st_t}:{info_t} || simp={st_s}:{info_s}")

    def test_diag_udiv_d7_w64(self):
        spec = [("udiv", 0, 1, 0, 0)]
        res = const_div.synthesize(spec, [7], 1, width=64)
        self.assertIsNotNone(res)
        prog, csts, _ = res
        targ = prog_to_lean(spec, [7], 1, None, 64)
        cand = prog_to_lean(prog, csts, 1, None, 64)
        nfacts = const_div.lean_nat_facts(spec, [7], 1, 64)
        variants = []
        variants.append(("nolet", nfacts, _inline_lets(cand)))
        variants.append(("no_rw_hQ", _drop_rw(nfacts, "hQ7"), cand))
        msgs = []
        for tag, facts, cand_v in variants:
            code = build_lean("v25diag2", targ, cand_v, 1, width=64,
                              nat_facts=facts, nat_mode="nat")
            st, info = self._run(code, "aegis_v25diag2.lean")
            msgs.append(f"{tag}={st} : {info}")
            if st == "OK":
                return
        self.fail(" || ".join(msgs))


if __name__ == "__main__":
    unittest.main()
