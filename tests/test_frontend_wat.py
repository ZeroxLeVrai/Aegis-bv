"""Tests du frontend WAT : sous-ensemble une fonction / expression folded."""

import os
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
AEGIS = os.path.join(ROOT, "aegis_bv")
for _p in (AEGIS, ROOT):
    if _p not in sys.path:
        sys.path.insert(0, _p)

from frontend import parse_wat  # noqa: E402
from ir import MASK, prog_on_tests  # noqa: E402

import unittest  # noqa: E402


def wat(body, params="(param i64)", export=True):
    ex = '(export "f") ' if export else ""
    return f'(module (func {ex}{params} (result i64) {body}))'


class TestWATValid(unittest.TestCase):
    def test_one_input_folded(self):
        text = wat("(i64.add (local.get 0) (i64.const 1))")
        prog, consts, n = parse_wat(text)
        self.assertEqual(n, 1)
        got = prog_on_tests(prog, consts, n, [(41, 0)])
        self.assertEqual(got[0], 42)

    def test_two_inputs_grouped_params(self):
        text = wat("(i64.add (local.get 0) (local.get 1))",
                   params="(param i64 i64)")
        prog, consts, n = parse_wat(text)
        self.assertEqual(n, 2)
        got = prog_on_tests(prog, consts, n, [(3, 4)])
        self.assertEqual(got[0], 7)

    def test_two_inputs_separate_params(self):
        text = wat("(i64.mul (local.get 0) (local.get 1))",
                   params="(param i64) (param i64)")
        prog, consts, n = parse_wat(text)
        self.assertEqual(n, 2)
        got = prog_on_tests(prog, consts, n, [(3, 4)])
        self.assertEqual(got[0], 12)

    def test_return_value_is_real_one(self):
        """La valeur retournée est celle du `result`, pas la dernière lue."""
        text = wat("(i64.sub (i64.add (local.get 0) (i64.const 1)) "
                   "(i64.const 1))")
        prog, consts, n = parse_wat(text)
        for x in range(64):
            got = prog_on_tests(prog, consts, n, [(x, 0)])[0]
            self.assertEqual(got, x & MASK)

    def test_nested_expression(self):
        text = wat("(i64.xor (local.get 0) "
                   "(i64.and (local.get 0) (i64.const 1)))")
        prog, consts, n = parse_wat(text)
        for x in range(64):
            got = prog_on_tests(prog, consts, n, [(x, 0)])[0]
            self.assertEqual(got, x ^ (x & 1))

    def test_naked_mnemonics(self):
        text = wat("(add (local.get 0) (i64.const 2))")
        prog, consts, n = parse_wat(text)
        got = prog_on_tests(prog, consts, n, [(5, 0)])
        self.assertEqual(got[0], 7)

    def test_no_export_ok(self):
        text = wat("(i64.add (local.get 0) (i64.const 1))", export=False)
        prog, _consts, n = parse_wat(text)
        self.assertEqual(n, 1)


class TestWATRejected(unittest.TestCase):
    def reject(self, text):
        with self.assertRaises(ValueError):
            parse_wat(text)

    def test_no_function(self):
        self.reject("(module)")

    def test_two_functions(self):
        text = ('(module (func (param i64) (result i64) '
                '(i64.add (local.get 0) (i64.const 1)))'
                '(func (param i64) (result i64) (local.get 0)))')
        self.reject(text)

    def test_non_param_local_rejected(self):
        text = wat("(i64.add (local.get 1) (i64.const 1))")
        self.reject(text)

    def test_i32_param_rejected(self):
        self.reject(wat("(local.get 0)", params="(param i32)"))

    def test_i32_op_rejected(self):
        self.reject(wat("(i32.add (local.get 0) (i32.const 1))"))

    def test_dynamic_shift_rejected(self):
        text = wat("(i64.shl (local.get 0) (local.get 0))")
        self.reject(text)

    def test_unsupported_syntax_rejected(self):
        self.reject(wat("(i64.popcnt (local.get 0))"))
        self.reject(wat("(block (i64.add (local.get 0) (i64.const 1)))"))
        self.reject(wat("(i64.div_s (local.get 0) (i64.const 2))"))

    def test_missing_result_rejected(self):
        self.reject('(module (func (param i64) (local.get 0)))')

    def test_leftover_tokens_rejected(self):
        self.reject(wat("(i64.add (local.get 0) (i64.const 1)) "
                        "(i64.const 2)"))


if __name__ == "__main__":
    unittest.main()
