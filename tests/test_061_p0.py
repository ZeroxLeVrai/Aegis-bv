"""Tests 0.6.1 P0 — labels numériques Clang 18+ et abaissement
llvm.cttz/llvm.ctlz en IR pur (ll_ast.py)."""

import os
import sys
import unittest

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)),
                                "..", "aegis_bv"))

import ll_ast


class TestNumericLabels(unittest.TestCase):
    """P0.1 : Clang 18+ -O0 + mem2reg génère des labels numériques
    (4:, 6:, 8:) pour les if/else. lift_diamonds doit les convertir
    en select sans branchement."""

    LL_NUMERIC = """\
define i64 @pick(i64 %x, i64 %y) {
entry:
  %c = icmp ult i64 %x, %y
  br i1 %c, label %4, label %6
4:
  %a = add i64 %x, 1
  br label %8
6:
  %b = add i64 %y, 2
  br label %8
8:
  %r = phi i64 [ %a, %4 ], [ %b, %6 ]
  ret i64 %r
}
"""

    def test_parse_numeric_labels(self):
        mod = ll_ast.parse_module(self.LL_NUMERIC)
        self.assertEqual(len(mod.functions), 1)
        labels = [b.label for b in mod.functions[0].blocks if b.insts]
        self.assertIn("4", labels)
        self.assertIn("6", labels)
        self.assertIn("8", labels)

    def test_lift_diamond_numeric(self):
        mod = ll_ast.parse_module(self.LL_NUMERIC)
        segs = ll_ast.lift_diamonds(mod.functions[0])
        self.assertEqual(len(segs), 1,
                         "Le losange numérique doit être levé en select")
        seg = segs[0]
        self.assertEqual(seg["kind"], "diamond")
        # Le phi doit être converti en select
        selects = [ln for ln in seg["lines"] if "select" in ln]
        self.assertEqual(len(selects), 1,
                         "Un phi → un select attendu")

    def test_lift_diamond_named_still_works(self):
        """Régression : les labels nommés classiques doivent continuer
        à fonctionner."""
        text = """\
define i64 @pick(i64 %x, i64 %y) {
entry:
  %c = icmp ult i64 %x, %y
  br i1 %c, label %then, label %else
then:
  %a = add i64 %x, 1
  br label %merge
else:
  %b = add i64 %y, 2
  br label %merge
merge:
  %r = phi i64 [ %a, %then ], [ %b, %else ]
  ret i64 %r
}
"""
        mod = ll_ast.parse_module(text)
        segs = ll_ast.lift_diamonds(mod.functions[0])
        self.assertEqual(len(segs), 1)


class TestCttzCtlzLowering(unittest.TestCase):
    """P0.2 : abaissement de @llvm.cttz.iN et @llvm.ctlz.iN en IR pur
    (recherche dichotomique + select, sans branchement)."""

    def test_cttz_i64_lowered(self):
        text = """\
define i64 @ctz(i64 %x) {
entry:
  %r = call i64 @llvm.cttz.i64(i64 %x, i1 false)
  ret i64 %r
}
"""
        out = ll_ast.lower_llvm_intrinsics(text)
        self.assertNotIn("llvm.cttz", out,
                         "L'appel cttz doit être abaissé en IR pur")
        self.assertIn("select", out)
        self.assertIn("lshr", out)
        self.assertEqual(ll_ast.count_lowerable_intrinsics(text), 1)

    def test_ctlz_i64_lowered(self):
        text = """\
define i64 @clz(i64 %x) {
entry:
  %r = call i64 @llvm.ctlz.i64(i64 %x, i1 false)
  ret i64 %r
}
"""
        out = ll_ast.lower_llvm_intrinsics(text)
        self.assertNotIn("llvm.ctlz", out)
        self.assertIn("select", out)
        self.assertIn("shl", out)
        self.assertEqual(ll_ast.count_lowerable_intrinsics(text), 1)

    def test_cttz_i32_lowered(self):
        text = """\
define i32 @ctz32(i32 %x) {
entry:
  %r = call i32 @llvm.cttz.i32(i32 %x, i1 false)
  ret i32 %r
}
"""
        out = ll_ast.lower_llvm_intrinsics(text)
        self.assertNotIn("llvm.cttz", out)
        self.assertIn("i32", out)
        self.assertEqual(ll_ast.count_lowerable_intrinsics(text), 1)

    def test_cttz_i8_lowered(self):
        text = """\
define i8 @ctz8(i8 %x) {
entry:
  %r = call i8 @llvm.cttz.i8(i8 %x, i1 false)
  ret i8 %r
}
"""
        out = ll_ast.lower_llvm_intrinsics(text)
        self.assertNotIn("llvm.cttz", out)
        self.assertIn("i8", out)
        self.assertEqual(ll_ast.count_lowerable_intrinsics(text), 1)

    def test_existing_intrinsics_still_work(self):
        """Régression : bswap, bitreverse, fshl, umin etc. doivent
        continuer à être abaissés en i64."""
        for intrinsic, args in (
            ("bswap", "i64 %x"),
            ("bitreverse", "i64 %x"),
            ("fshl", "i64 %x, i64 %x, i64 13"),
            ("fshr", "i64 %x, i64 %x, i64 13"),
            ("umin", "i64 %x, i64 %y"),
            ("umax", "i64 %x, i64 %y"),
            ("smin", "i64 %x, i64 %y"),
            ("smax", "i64 %x, i64 %y"),
        ):
            text = f"""\
define i64 @f(i64 %x, i64 %y) {{
entry:
  %r = call i64 @llvm.{intrinsic}.i64({args})
  ret i64 %r
}}
"""
            out = ll_ast.lower_llvm_intrinsics(text)
            self.assertNotIn(f"llvm.{intrinsic}", out,
                             f"{intrinsic} doit être abaissé")
            self.assertEqual(ll_ast.count_lowerable_intrinsics(text), 1,
                             f"{intrinsic} doit être compté")

    def test_non_i64_other_intrinsics_rejected(self):
        """bswap/fshl/etc. en i32 ne sont PAS abaissés (fail-closed :
        le modèle IR du dépôt est 64 bits)."""
        text = """\
define i32 @f(i32 %x) {
entry:
  %r = call i32 @llvm.bswap.i32(i32 %x)
  ret i32 %r
}
"""
        out = ll_ast.lower_llvm_intrinsics(text)
        self.assertIn("llvm.bswap", out,
                      "bswap.i32 ne doit pas être abaissé (fail-closed)")
        self.assertEqual(ll_ast.count_lowerable_intrinsics(text), 0)

    def test_unknown_intrinsic_untouched(self):
        text = """\
define i64 @f(i64 %x) {
entry:
  %r = call i64 @llvm.unknown.i64(i64 %x)
  ret i64 %r
}
"""
        out = ll_ast.lower_llvm_intrinsics(text)
        self.assertEqual(out, text)
        self.assertEqual(ll_ast.count_lowerable_intrinsics(text), 0)


if __name__ == "__main__":
    unittest.main()
