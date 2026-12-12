"""Tests du frontend LLVM IR : sous-ensemble SSA linéaire strict."""

import os
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
AEGIS = os.path.join(ROOT, "aegis_bv")
for _p in (AEGIS, ROOT):
    if _p not in sys.path:
        sys.path.insert(0, _p)

from frontend import parse_ll  # noqa: E402
from ir import MASK, prog_on_tests  # noqa: E402

import unittest  # noqa: E402


def ll(body, params="i64 %x"):
    return f"define i64 @f({params}) {{\n{body}\n}}\n"


GOOD = ll("  %a = add i64 %x, 1\n  ret i64 %a")


class TestLLVMValid(unittest.TestCase):
    def test_rustc_attributes_on_definition_and_parameters(self):
        text = (
            "define noundef i64 @rust_mul315(i64 noundef %x) "
            "local_unnamed_addr #0 {\n"
            "  %m = mul i64 %x, 315\n"
            "  ret i64 %m\n"
            "}\n")
        prog, consts, n = parse_ll(text)
        self.assertEqual(n, 1)
        self.assertEqual(prog[0][0], "mul")
        self.assertEqual(prog_on_tests(prog, consts, n, [(7, 0)])[0],
                         7 * 315)

    def test_simple_add(self):
        prog, consts, n = parse_ll(GOOD)
        self.assertEqual(n, 1)
        got = prog_on_tests(prog, consts, n, [(41, 0)])
        self.assertEqual(got[0], 42)

    def test_ret_older_register(self):
        text = ll("  %a = add i64 %x, 1\n  %b = add i64 %a, 2\n  ret i64 %a")
        prog, consts, n = parse_ll(text)
        self.assertEqual(len(prog), 1)
        got = prog_on_tests(prog, consts, n, [(41, 0)])
        self.assertEqual(got[0], 42)

    def test_ret_last_register(self):
        text = ll("  %a = add i64 %x, 1\n  %b = add i64 %a, 2\n  ret i64 %b")
        prog, consts, n = parse_ll(text)
        got = prog_on_tests(prog, consts, n, [(41, 0)])
        self.assertEqual(got[0], 44)

    def test_late_const_does_not_corrupt_registers(self):
        """Bug V13.2 : une constante introduite APRÈS une instruction ne doit
        pas décaler les registres déjà alloués."""
        text = ll("  %a = add i64 %x, 1\n  %b = add i64 %a, 2\n  ret i64 %a")
        prog, consts, n = parse_ll(text)
        for x in range(256):
            got = prog_on_tests(prog, consts, n, [(x, 0)])[0]
            self.assertEqual(got, (x + 1) & MASK, msg=f"x={x}")

    def test_two_params_i64(self):
        text = ll("  %a = add i64 %x, %y\n  ret i64 %a", params="i64 %x, i64 %y")
        prog, consts, n = parse_ll(text)
        self.assertEqual(n, 2)
        got = prog_on_tests(prog, consts, n, [(3, 4)])
        self.assertEqual(got[0], 7)

    def test_constant_operand(self):
        text = ll("  %a = mul i64 %x, 3\n  ret i64 %a")
        prog, consts, n = parse_ll(text)
        got = prog_on_tests(prog, consts, n, [(5, 0)])
        self.assertEqual(got[0], 15)

    def test_shift_constant(self):
        text = ll("  %a = shl i64 %x, 3\n  ret i64 %a")
        prog, consts, n = parse_ll(text)
        got = prog_on_tests(prog, consts, n, [(5, 0)])
        self.assertEqual(got[0], 40)


class TestLLVMRejected(unittest.TestCase):
    def reject(self, text):
        with self.assertRaises(ValueError):
            parse_ll(text)

    def test_two_functions(self):
        text = (ll("  %a = add i64 %x, 1\n  ret i64 %a")
                + ll("  %b = add i64 %x, 2\n  ret i64 %b").replace("@f", "@g"))
        self.reject(text)

    def test_i32_param_rejected(self):
        self.reject(ll("  ret i64 %x", params="i32 %x"))

    def test_three_params_rejected(self):
        self.reject(ll("  ret i64 %x",
                       params="i64 %x, i64 %y, i64 %z"))

    def test_dynamic_shift_rejected(self):
        self.reject(ll("  %a = shl i64 %x, %y",
                       params="i64 %x, i64 %y"))

    def test_shift_64_rejected(self):
        self.reject(ll("  %a = shl i64 %x, 64"))

    def test_negative_shift_rejected(self):
        self.reject(ll("  %a = lshr i64 %x, -1"))

    def test_nsw_rejected(self):
        self.reject(ll("  %a = add nsw i64 %x, 1"))

    def test_nuw_rejected(self):
        self.reject(ll("  %a = add nuw i64 %x, 1"))

    def test_exact_rejected(self):
        self.reject(ll("  %a = ashr exact i64 %x, 2"))

    def test_phi_rejected(self):
        self.reject(ll("  %a = phi i64 [ 0, %entry ], [ 1, %other ]\n"
                       "  ret i64 %a"))

    def test_br_rejected(self):
        self.reject(ll("  br label %next\n  ret i64 %x"))

    def test_call_rejected(self):
        self.reject(ll("  %a = call i64 @g(i64 %x)\n  ret i64 %a"))

    def test_undefined_ssa_rejected(self):
        self.reject(ll("  %a = add i64 %q, 1\n  ret i64 %a"))

    def test_ret_constant_rejected(self):
        self.reject(ll("  ret i64 7"))

    def test_no_ret_rejected(self):
        self.reject(ll("  %a = add i64 %x, 1"))

    def test_unknown_instruction_rejected(self):
        # V25 : udiv/urem NON signés sont DÉSORMAIS dans le sous-ensemble ;
        # la division SIGNÉE (sdiv) reste hors domaine (sémantique non
        # modélisée par l'IR BitVec).
        self.reject(ll("  %a = sdiv i64 %x, 2\n  ret i64 %a"))


if __name__ == "__main__":
    unittest.main()
