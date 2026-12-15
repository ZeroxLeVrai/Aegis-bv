"""Tests 0.5.3 — br/phi abaissés en diamants acycliques (étape 2).

`frontend._lower_ll_cfg` abaisse un CFG acyclique borné aux diamants en
SSA linéaire AVANT les passes existantes : les bras sont émis
séquentiellement avec renommage SSA frais, chaque `phi` de la jointure
(plusieurs phi simultanés, type iN ou ptr) devient
`select i1 %c, vT, vF`. L'abaissement est sain parce que l'IR modélisé
est pur — SAUF pour les instructions poison (divisions), refusées dans
les bras (exécution spéculative jamais prouvée ici).

Refus fail-closed explicites : back-edge/boucle (`loop/back-edge not
modeled`), diamant imbriqué dans un bras, bras avec ret, phi à plus de 2
prédécesseurs, phi multi-edge, valeur de bras utilisée hors phi, bras
partagé, jointure partagée.
"""

import os
import sys
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT)
sys.path.insert(0, os.path.join(ROOT, "aegis_bv"))

from frontend import parse_ll  # noqa: E402
from ir import prog_on_tests, validate_regs  # noqa: E402


DIAMOND = """define i64 @f(i64 %x, i64 %y) {
  %c = icmp slt i64 %x, %y
  br i1 %c, label %then, label %else

then:
  %a = add i64 %x, %y
  br label %merge

else:
  %b = sub i64 %x, %y
  br label %merge

merge:
  %r = phi i64 [ %a, %then ], [ %b, %else ]
  ret i64 %r
}
"""


class TestDiamondLowering(unittest.TestCase):
    """Diamants acycliques abaissés en select — différentiel."""

    def test_simple_diamond(self):
        prog, consts, n, cfg = parse_ll(DIAMOND, return_cfg=True)
        self.assertEqual(cfg, "diamond")
        validate_regs(prog, consts, n)
        got = prog_on_tests(prog, consts, n, [(3, 7), (9, 2), (5, 5)])
        self.assertEqual(got, [10, 7, 0])

    def test_parse_ll_default_returns_three(self):
        prog, consts, n = parse_ll(DIAMOND)
        validate_regs(prog, consts, n)
        self.assertEqual(len(prog), 4)

    def test_multiple_phis(self):
        text = """define i64 @f(i64 %x, i64 %y) {
  %c = icmp slt i64 %x, %y
  br i1 %c, label %then, label %else

then:
  %a = add i64 %x, 1
  %b = mul i64 %a, 2
  br label %merge

else:
  %d = sub i64 %y, 1
  br label %merge

merge:
  %r1 = phi i64 [ %b, %then ], [ %d, %else ]
  %r2 = phi i64 [ %a, %then ], [ %x, %else ]
  %s = add i64 %r1, %r2
  ret i64 %s
}
"""
        prog, consts, n, cfg = parse_ll(text, return_cfg=True)
        self.assertEqual(cfg, "diamond")
        validate_regs(prog, consts, n)
        got = prog_on_tests(prog, consts, n, [(3, 7), (9, 2)])
        self.assertEqual(got, [12, 10])

    def test_triangle_empty_arm(self):
        text = """define i64 @f(i64 %x) {
entry:
  %c = icmp eq i64 %x, 0
  br i1 %c, label %merge, label %then

then:
  %v = add i64 %x, 1
  br label %merge

merge:
  %r = phi i64 [ %x, %entry ], [ %v, %then ]
  ret i64 %r
}
"""
        prog, consts, n, cfg = parse_ll(text, return_cfg=True)
        self.assertEqual(cfg, "diamond")
        validate_regs(prog, consts, n)
        got = prog_on_tests(prog, consts, n, [(0, 5), (5, 6)])
        self.assertEqual(got, [0, 6])

    def test_chain_of_diamonds(self):
        text = """define i64 @f(i64 %x, i64 %y) {
  %c1 = icmp slt i64 %x, %y
  br i1 %c1, label %a1, label %b1

a1:
  %va = add i64 %x, 1
  br label %m1

b1:
  %vb = add i64 %y, 1
  br label %m1

m1:
  %r1 = phi i64 [ %va, %a1 ], [ %vb, %b1 ]
  %c2 = icmp eq i64 %r1, 5
  br i1 %c2, label %a2, label %b2

a2:
  %wa = mul i64 %r1, 10
  br label %m2

b2:
  %wb = mul i64 %r1, 100
  br label %m2

m2:
  %r2 = phi i64 [ %wa, %a2 ], [ %wb, %b2 ]
  ret i64 %r2
}
"""
        prog, consts, n, cfg = parse_ll(text, return_cfg=True)
        self.assertEqual(cfg, "diamond")
        validate_regs(prog, consts, n)
        got = prog_on_tests(prog, consts, n, [(2, 3), (4, 5), (1, 3)])
        self.assertEqual(got, [300, 50, 200])

    def test_phi_constant_arms(self):
        text = """define i64 @f(i64 %x) {
  %c = icmp eq i64 %x, 0
  br i1 %c, label %z, label %nz

z:
  br label %merge

nz:
  br label %merge

merge:
  %r = phi i64 [ 7, %z ], [ 9, %nz ]
  %s = add i64 %r, %x
  ret i64 %s
}
"""
        prog, consts, n, cfg = parse_ll(text, return_cfg=True)
        self.assertEqual(cfg, "diamond")
        validate_regs(prog, consts, n)
        got = prog_on_tests(prog, consts, n, [(1, 2), (2, 2)])
        self.assertEqual(got, [10, 11])

    def test_single_block_is_linear(self):
        prog, consts, n, cfg = parse_ll(
            "define i64 @f(i64 %x) {\n"
            "  %r = add i64 %x, 1\n"
            "  ret i64 %r\n"
            "}\n", return_cfg=True)
        self.assertEqual(cfg, "linear")


class TestCfgFailClosed(unittest.TestCase):
    """Refus explicites, jamais approximés."""

    def _refuse(self, text, frag):
        with self.assertRaises(ValueError) as cm:
            parse_ll(text)
        self.assertIn(frag, str(cm.exception))

    def test_back_edge_loop(self):
        self._refuse(
            "define i64 @f(i64 %x) {\n"
            "entry:\n"
            "  %c = icmp slt i64 %x, 10\n"
            "  br i1 %c, label %loop, label %out\n"
            "\n"
            "loop:\n"
            "  %x2 = add i64 %x, 1\n"
            "  br label %entry\n"
            "\n"
            "out:\n"
            "  ret i64 %x2\n"
            "}\n",
            "back-edge")

    def test_nested_diamond(self):
        self._refuse(
            "define i64 @f(i64 %x, i64 %y) {\n"
            "  %c = icmp slt i64 %x, %y\n"
            "  br i1 %c, label %then, label %else\n"
            "\n"
            "then:\n"
            "  %c2 = icmp slt i64 %x, 3\n"
            "  br i1 %c2, label %t2, label %e2\n"
            "\n"
            "t2:\n"
            "  br label %merge\n"
            "\n"
            "e2:\n"
            "  br label %merge\n"
            "\n"
            "else:\n"
            "  br label %merge\n"
            "\n"
            "merge:\n"
            "  %r = phi i64 [ %x, %then ], [ %y, %else ]\n"
            "  ret i64 %r\n"
            "}\n",
            "CFG non reconnu")

    def test_phi_three_predecessors(self):
        self._refuse(
            "define i64 @f(i64 %x, i64 %y) {\n"
            "  %c = icmp slt i64 %x, %y\n"
            "  br i1 %c, label %then, label %else\n"
            "\n"
            "then:\n"
            "  %a = add i64 %x, 1\n"
            "  br label %merge\n"
            "\n"
            "else:\n"
            "  %b = add i64 %y, 1\n"
            "  br label %merge\n"
            "\n"
            "merge:\n"
            "  %r = phi i64 [ %a, %then ], [ %b, %else ], [ %x, %then ]\n"
            "  ret i64 %r\n"
            "}\n",
            "prédécesseurs")

    def test_phi_multi_edge_same_label(self):
        self._refuse(
            "define i64 @f(i64 %x, i64 %y) {\n"
            "  %c = icmp slt i64 %x, %y\n"
            "  br i1 %c, label %then, label %else\n"
            "\n"
            "then:\n"
            "  %a = add i64 %x, 1\n"
            "  br label %merge\n"
            "\n"
            "else:\n"
            "  %b = add i64 %y, 1\n"
            "  br label %merge\n"
            "\n"
            "merge:\n"
            "  %r = phi i64 [ %a, %then ], [ %b, %then ]\n"
            "  ret i64 %r\n"
            "}\n",
            "multi-edge")

    def test_arm_value_used_without_phi(self):
        self._refuse(
            "define i64 @f(i64 %x, i64 %y) {\n"
            "  %c = icmp slt i64 %x, %y\n"
            "  br i1 %c, label %then, label %else\n"
            "\n"
            "then:\n"
            "  %a = add i64 %x, 1\n"
            "  br label %merge\n"
            "\n"
            "else:\n"
            "  %b = add i64 %y, 1\n"
            "  br label %merge\n"
            "\n"
            "merge:\n"
            "  %r = phi i64 [ %a, %then ], [ %b, %else ]\n"
            "  %s = add i64 %a, 1\n"
            "  ret i64 %s\n"
            "}\n",
            "sans phi")

    def test_speculative_division_in_arm(self):
        self._refuse(
            "define i64 @f(i64 %x, i64 %y, i64 %z) {\n"
            "  %c = icmp slt i64 %x, %y\n"
            "  br i1 %c, label %then, label %else\n"
            "\n"
            "then:\n"
            "  %a = udiv i64 %x, %z\n"
            "  br label %merge\n"
            "\n"
            "else:\n"
            "  br label %merge\n"
            "\n"
            "merge:\n"
            "  %r = phi i64 [ %a, %then ], [ %x, 0 ]\n"
            "  ret i64 %r\n"
            "}\n",
            "spéculative")


class TestTcbCfgField(unittest.TestCase):
    """Champ cfg= dans la ligne [TCB] pipeline (demandé pour les runs
    comparatifs : savoir si un bench tournait sur un diamant)."""

    def test_rejected_line_carries_cfg(self):
        import io
        from contextlib import redirect_stderr
        import pipeline
        buf = io.StringIO()
        with redirect_stderr(buf):
            pipeline.optimize([("add", 0, 1, 0, 0)], [0, 1], 1,
                              name="cfgprobe", width=999, cfg_label="diamond", verbose=False)
        line = [l for l in buf.getvalue().splitlines()
                if l.startswith("[TCB] pipeline cfgprobe")]
        self.assertTrue(line)
        self.assertIn("cfg=diamond", line[0])

    def test_no_cfg_field_when_unknown(self):
        import io
        from contextlib import redirect_stderr
        import pipeline
        buf = io.StringIO()
        with redirect_stderr(buf):
            pipeline.optimize([("add", 0, 1, 0, 0)], [0, 1], 1,
                              name="cfgprobe2", width=999, verbose=False)
        line = [l for l in buf.getvalue().splitlines()
                if l.startswith("[TCB] pipeline cfgprobe2")]
        self.assertTrue(line)
        self.assertNotIn("cfg=", line[0])


if __name__ == "__main__":
    unittest.main()
