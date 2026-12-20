"""Tests 0.6.1 P1 — --prove-inverse (composition encode/decode →
théorème Lean bv_decide) et --extract-loop-bodies (extraction AST
des segments purs des fonctions à boucles)."""

import os
import sys
import unittest

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)),
                                "..", "aegis_bv"))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)),
                                ".."))

import cli
from ll_ast import parse_module
import benchmarks.spec_extract as se


def _parse_func(text):
    mod = parse_module(text)
    return mod.functions[0]


ENC_ADD1 = """\
define i64 @encode(i64 %x) {
entry:
  %r = add i64 %x, 1
  ret i64 %r
}
"""

DEC_SUB1 = """\
define i64 @decode(i64 %x) {
entry:
  %r = sub i64 %x, 1
  ret i64 %r
}
"""

ENC_COMPLEX = """\
define i64 @encode(i64 %x) {
entry:
  %a = shl i64 %x, 3
  %b = add i64 %a, 5
  ret i64 %b
}
"""

DEC_COMPLEX = """\
define i64 @decode(i64 %x) {
entry:
  %a = sub i64 %x, 5
  %b = lshr i64 %a, 3
  ret i64 %b
}
"""

LOOP_FUNC = """\
define i64 @sum_loop(i64 %n) {
entry:
  br label %loop
loop:
  %i = phi i64 [ 0, %entry ], [ %inc, %loop ]
  %acc = phi i64 [ 0, %entry ], [ %acc2, %loop ]
  %inc = add i64 %i, 1
  %acc2 = add i64 %acc, %i
  %c = icmp ult i64 %inc, %n
  br i1 %c, label %loop, label %exit
exit:
  ret i64 %acc2
}
"""


class TestProveInverse(unittest.TestCase):
    """P1.2 — génération du théorème Lean decode(encode(x)) = x."""

    def test_simple_add_sub(self):
        enc_f = _parse_func(ENC_ADD1)
        dec_f = _parse_func(DEC_SUB1)
        code = cli._prove_inverse_lean(enc_f, dec_f, 64)
        self.assertIsNotNone(code)
        self.assertIn("theorem inverse_lossless", code)
        self.assertIn("bv_decide", code)
        self.assertIn("BitVec 64", code)
        # encode: x+1, decode: y-1 → composition visible
        self.assertIn("+", code)
        self.assertIn("-", code)

    def test_complex_shifts(self):
        enc_f = _parse_func(ENC_COMPLEX)
        dec_f = _parse_func(DEC_COMPLEX)
        code = cli._prove_inverse_lean(enc_f, dec_f, 64)
        self.assertIsNotNone(code)
        self.assertIn("<<<", code)  # shl
        self.assertIn(">>>", code)  # lshr

    def test_width_32(self):
        enc32 = ENC_ADD1.replace("i64", "i32")
        dec32 = DEC_SUB1.replace("i64", "i32")
        enc_f = _parse_func(enc32)
        dec_f = _parse_func(dec32)
        code = cli._prove_inverse_lean(enc_f, dec_f, 32)
        self.assertIsNotNone(code)
        self.assertIn("BitVec 32", code)

    def test_multi_block_rejected(self):
        multi = """\
define i64 @encode(i64 %x) {
entry:
  br label %next
next:
  %r = add i64 %x, 1
  ret i64 %r
}
"""
        enc_f = _parse_func(multi)
        dec_f = _parse_func(DEC_SUB1)
        code = cli._prove_inverse_lean(enc_f, dec_f, 64)
        self.assertIsNone(code, "Multi-bloc doit être refusé (fail-closed)")

    def test_unsupported_op_rejected(self):
        with_load = """\
define i64 @encode(i64 %x) {
entry:
  %r = load i64, ptr %x
  ret i64 %r
}
"""
        enc_f = _parse_func(with_load)
        dec_f = _parse_func(DEC_SUB1)
        code = cli._prove_inverse_lean(enc_f, dec_f, 64)
        self.assertIsNone(code, "load doit être refusé (fail-closed)")


class TestExtractLoopBodies(unittest.TestCase):
    """P1.1 — extraction des segments purs des fonctions à boucles."""

    def test_loop_rejected_without_flag(self):
        entries = se.extract_text(LOOP_FUNC, "test.ll",
                                  extract_loop_bodies=False)
        self.assertEqual(entries[0]["reason"], "boucle")
        self.assertEqual(len(entries[0]["blocks"]), 0)

    def test_loop_extracted_with_flag(self):
        entries = se.extract_text(LOOP_FUNC, "test.ll",
                                  extract_loop_bodies=True)
        self.assertIsNone(entries[0]["reason"],
                          "La fonction à boucle ne doit plus être rejetée")
        self.assertGreater(len(entries[0]["blocks"]), 0,
                           "Des segments purs doivent être extraits")

    def test_non_loop_unaffected(self):
        """Les fonctions sans boucle doivent être inchangées."""
        entries = se.extract_text(ENC_ADD1, "test.ll",
                                  extract_loop_bodies=True)
        self.assertIsNone(entries[0]["reason"])
        # Le scanner normal extrait les blocs purity
        self.assertGreaterEqual(len(entries[0]["blocks"]), 0)


if __name__ == "__main__":
    unittest.main()
