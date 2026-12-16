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


class TestLLVMClangSyntax(unittest.TestCase):
    """Syntaxe clang -S -emit-llvm réelle : ce qui est ACCEPTÉ (attributs,
    commentaires, constantes négatives, paramètre vecteur) et ce qui est
    REJETÉ fail-closed (hex, métadonnées !dbg, zeroext) — documenté, jamais
    mal interprété."""

    def test_dso_local_attr_group(self):
        text = ("define dso_local i64 @f(i64 noundef %x) "
                "local_unnamed_addr #0 {\n"
                "  %a = mul i64 %x, 315\n"
                "  ret i64 %a\n"
                "}\n")
        prog, consts, n = parse_ll(text)
        self.assertEqual(n, 1)
        self.assertEqual(prog[0][0], "mul")
        self.assertIn(315, consts)

    def test_align_on_param(self):
        prog, consts, n = parse_ll(ll("  %a = add i64 %x, 1\n  ret i64 %a",
                                      params="i64 align 8 %x"))
        self.assertEqual(n, 1)
        self.assertEqual(prog_on_tests(prog, consts, n, [(41, 0)])[0], 42)

    def test_trailing_line_comment(self):
        text = ll("  %a = add i64 %x, 1  ; commentaire clang\n  ret i64 %a")
        prog, consts, n = parse_ll(text)
        self.assertEqual(prog_on_tests(prog, consts, n, [(1, 0)])[0], 2)

    def test_negative_decimal_const(self):
        prog, consts, n = parse_ll(
            ll("  %a = add i64 %x, -1\n  ret i64 %a"))
        self.assertEqual(
            prog_on_tests(prog, consts, n, [(0, 0)])[0] & MASK,
            (-1) & MASK)

    def test_vector_param_accepted_as_opaque(self):
        """Un paramètre <4 x i32> est accepté (type opaque pour le chemin
        scalaire) : les instructions restent i64."""
        text = ll("  %a = add i64 %x, 1\n  ret i64 %a",
                  params="<4 x i32> %v, i64 %x")
        prog, consts, n = parse_ll(text)
        self.assertEqual(n, 2)

    def test_hex_literal_rejected_fail_closed(self):
        with self.assertRaises(ValueError) as cm:
            parse_ll(ll("  %a = xor i64 %x, 0xFF\n  ret i64 %a"))
        self.assertIn("hors sous-ensemble", str(cm.exception))

    def test_dbg_metadata_rejected_fail_closed(self):
        with self.assertRaises(ValueError) as cm:
            parse_ll(ll("  %a = add i64 %x, 1, !dbg !7\n  ret i64 %a"))
        self.assertIn("hors sous-ensemble", str(cm.exception))

    def test_zeroext_param_rejected_fail_closed(self):
        with self.assertRaises(ValueError) as cm:
            parse_ll(ll("  %a = add i64 %x, 1\n  ret i64 %a",
                        params="i64 zeroext %x"))
        self.assertIn("paramètre LLVM non supporté", str(cm.exception))


class TestLLVMRejected(unittest.TestCase):
    def reject(self, text):
        with self.assertRaises(ValueError):
            parse_ll(text)

    def test_two_functions(self):
        text = (ll("  %a = add i64 %x, 1\n  ret i64 %a")
                + ll("  %b = add i64 %x, 2\n  ret i64 %b").replace("@f", "@g"))
        self.reject(text)

    def test_bare_param_ret_rejected(self):
        self.reject(ll("  ret i64 %x"))

    def test_i32_param_masked_faithful(self):
        # 0.5.6 — abaissage fidèle : un paramètre i32 est masqué à
        # l'entrée (valeur = zero-extend 64 bits), le ret suit.
        prog, consts, n = parse_ll(
            ll("  ret i64 %x", params="i32 %x"))
        from ir import prog_on_tests
        tests = [(0,), (2 ** 32 - 1,), (2 ** 32 + 5,), (7,)]
        got = prog_on_tests(prog, consts, n, tests)
        for (x,), g in zip(tests, got):
            self.assertEqual(g, x & 0xFFFFFFFF)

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
