"""Tests du frontend C-like : tokenizer strict, constantes, sémantique."""

import os
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
AEGIS = os.path.join(ROOT, "aegis_bv")
for _p in (AEGIS, ROOT):
    if _p not in sys.path:
        sys.path.insert(0, _p)

from frontend import parse_expr  # noqa: E402
from ir import MASK, prog_on_tests  # noqa: E402

import unittest  # noqa: E402


def values(n):
    return [(i * 2654435761 % (1 << 32), (i * 40503 + 7) % (1 << 32))
            for i in range(n)]


class TestTokenizer(unittest.TestCase):
    def test_hex_bin_oct_dec(self):
        for text, value in [("0x10", 16), ("0b101", 5), ("0o17", 15),
                            ("42", 42), ("007", 7)]:
            prog, consts, n = parse_expr(f"(x & {text})", 1)
            self.assertEqual(n, 1)
            self.assertIn(value, consts)
            got = prog_on_tests(prog, consts, n, [(0xABCDEF, 0)])
            self.assertEqual(got[0], 0xABCDEF & value)

    def test_invalid_char_rejected(self):
        for bad in ["(x @ y)", "(x $ 1)", "(x & 1.5)", "(x ## 1)"]:
            with self.assertRaises(ValueError):
                parse_expr(bad, 1)

    def test_trailing_tokens_rejected(self):
        with self.assertRaises(ValueError):
            parse_expr("(x + 1) 2", 1)
        with self.assertRaises(ValueError):
            parse_expr("(x + 1) )", 1)

    def test_empty_rejected(self):
        with self.assertRaises(ValueError):
            parse_expr("", 1)
        with self.assertRaises(ValueError):
            parse_expr("   ", 1)

    def test_y_requires_arity_2(self):
        # 0.6.0 (retours Colab) : `y` dans l'expression passe l'arité à 2
        # automatiquement au lieu de lever ValueError.
        _prog, _consts, n = parse_expr("(x + y)", 1)
        self.assertEqual(n, 2)
        prog, _consts, n = parse_expr("(x + y)", 2)
        self.assertEqual(n, 2)

    def test_bad_arity_rejected(self):
        with self.assertRaises(ValueError):
            parse_expr("(x + 1)", 3)


class TestConsts(unittest.TestCase):
    def test_extra_consts_merged(self):
        prog, consts, n = parse_expr("(x + 73)", 1, extra_consts=[3, 73])
        self.assertIn(3, consts)
        self.assertIn(73, consts)
        self.assertEqual(n, 1)

    def test_extra_consts_dedup(self):
        _prog, consts, _n = parse_expr("(x + 5)", 1, extra_consts=[5, 5, 0])
        self.assertEqual(consts.count(5), 1)

    def test_semantics_with_merged_pool(self):
        prog, consts, n = parse_expr("(x + 73)", 1, extra_consts=[3, 73])
        for x, _y in values(200):
            got = prog_on_tests(prog, consts, n, [(x, 0)])[0]
            self.assertEqual(got, (x + 73) & MASK)


class TestSemantics(unittest.TestCase):
    def test_isolate_lsb_10000(self):
        prog, consts, n = parse_expr("(x ^ (x & (x - 1)))", 1)
        for x, _y in values(10_000):
            got = prog_on_tests(prog, consts, n, [(x, 0)])[0]
            self.assertEqual(got, x ^ (x & ((x - 1) & MASK)))

    def test_two_inputs_10000(self):
        prog, consts, n = parse_expr("((x & y) + ((x ^ y) >> 1))", 2)
        for x, y in values(10_000):
            got = prog_on_tests(prog, consts, n, [(x, y)])[0]
            exp = ((x & y) + (((x ^ y) & MASK) >> 1)) & MASK
            self.assertEqual(got, exp)

    def test_shift_0_1_63(self):
        for s in (0, 1, 63):
            for text, fn in [(f"(x << {s})", lambda x, s=s: (x << s) & MASK),
                             (f"(x >> {s})", lambda x, s=s: (x >> s) & MASK)]:
                prog, consts, n = parse_expr(text, 1)
                for x, _y in values(300):
                    self.assertEqual(prog_on_tests(prog, consts, n,
                                                   [(x, 0)])[0], fn(x),
                                     msg=f"{text} x={x}")

    def test_neg_and_not(self):
        prog, consts, n = parse_expr("~(x - 3)", 1)
        for x, _y in values(500):
            got = prog_on_tests(prog, consts, n, [(x, 0)])[0]
            self.assertEqual(got, (~(x - 3)) & MASK)
        prog, consts, n = parse_expr("(-x)", 1)
        for x, _y in values(500):
            got = prog_on_tests(prog, consts, n, [(x, 0)])[0]
            self.assertEqual(got, (-x) & MASK)


if __name__ == "__main__":
    unittest.main()
