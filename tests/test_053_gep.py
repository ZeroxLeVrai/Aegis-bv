"""Tests 0.5.3 — getelementptr abaissé en arithmétique d'adresses pure.

Le frontend sémantique (`frontend.parse_ll`) modélise un pointeur comme
une BitVec 64 : `getelementptr` est abaissé en mul/add linéaires
(base + Σ idx_k · sizeof(ty_k)) à la frontière — aucun oracle
(egraph, Rust, SMT, Lean) n'est modifié.

Choix DOCUMENTÉ : `inbounds` est accepté comme arithmétique pure, car le
pipeline ne produit que des réécritures d'équivalence — la précondition
inbounds du programme original est préservée par toute réécriture
équivalente, et Aegis n'ajoute jamais d'hypothèse d'inbounds lui-même.

Refus fail-closed : struct (padding data-layout non modélisé), indice
non-i64 (sext non modélisé), arithmétique directe sur ptr, `ret ptr`,
`freeze ptr`, base non pointeur, use-before-def.
"""

import os
import sys
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT)
sys.path.insert(0, os.path.join(ROOT, "aegis_bv"))

from frontend import parse_ll  # noqa: E402
from ir import prog_on_tests, validate_regs  # noqa: E402

MASK64 = 0xFFFFFFFFFFFFFFFF


class TestGepAddressArithmetic(unittest.TestCase):
    """gep → mul/add linéaires, différentiel sur valeurs concrètes."""

    def test_symbolic_scalar_gep(self):
        prog, consts, n = parse_ll(
            "define i64 @f(ptr %p, i64 %i) {\n"
            "  %q = getelementptr i32, ptr %p, i64 %i\n"
            "  %r = ptrtoint ptr %q to i64\n"
            "  ret i64 %r\n"
            "}\n")
        validate_regs(prog, consts, n)
        got = prog_on_tests(prog, consts, n,
                            [(0x1000, 5), (0x1000, 0), (7, -3)])
        self.assertEqual(got[0], 0x1000 + 20)
        self.assertEqual(got[1], 0x1000)
        self.assertEqual(got[2] & MASK64, (7 - 12) & MASK64)

    def test_constant_index_folds_to_single_add(self):
        prog, consts, n = parse_ll(
            "define i64 @f(ptr %p, i64 %i) {\n"
            "  %q = getelementptr i32, ptr %p, i64 2\n"
            "  %r = ptrtoint ptr %q to i64\n"
            "  ret i64 %r\n"
            "}\n")
        self.assertEqual(prog, [("add", 0, 4, 0, 0)])
        validate_regs(prog, consts, n)

    def test_chained_gep_with_inbounds(self):
        prog, consts, n = parse_ll(
            "define i64 @f(ptr %p, i64 %i, i64 %j) {\n"
            "  %q = getelementptr inbounds i32, ptr %p, i64 %i\n"
            "  %w = getelementptr i32, ptr %q, i64 %j\n"
            "  %r = ptrtoint ptr %w to i64\n"
            "  ret i64 %r\n"
            "}\n")
        validate_regs(prog, consts, n)
        got = prog_on_tests(prog, consts, n, [(0, 1, 2)])
        self.assertEqual(got[0], 12)

    def test_array_two_symbolic_indices(self):
        prog, consts, n = parse_ll(
            "define i64 @f(ptr %p, i64 %i, i64 %j) {\n"
            "  %q = getelementptr [4 x i32], ptr %p, i64 %i, i64 %j\n"
            "  %r = ptrtoint ptr %q to i64\n"
            "  ret i64 %r\n"
            "}\n")
        validate_regs(prog, consts, n)
        got = prog_on_tests(prog, consts, n, [(0, 1, 2)])
        self.assertEqual(got[0], 24)

    def test_icmp_select_on_pointers(self):
        prog, consts, n = parse_ll(
            "define i64 @f(ptr %p, ptr %q, i64 %a, i64 %b) {\n"
            "  %c = icmp eq ptr %p, %q\n"
            "  %r = select i1 %c, ptr %p, ptr %q\n"
            "  %v = ptrtoint ptr %r to i64\n"
            "  ret i64 %v\n"
            "}\n")
        validate_regs(prog, consts, n)
        got = prog_on_tests(prog, consts, n, [(10, 10, 1, 2), (10, 11, 1, 2)])
        self.assertEqual(got[0], 10)
        self.assertEqual(got[1], 11)

    def test_inttoptr_gep_ptrtoint(self):
        prog, consts, n = parse_ll(
            "define i64 @f(i64 %x) {\n"
            "  %p = inttoptr i64 %x to ptr\n"
            "  %q = getelementptr i64, ptr %p, i64 3\n"
            "  %r = ptrtoint ptr %q to i64\n"
            "  ret i64 %r\n"
            "}\n")
        validate_regs(prog, consts, n)
        got = prog_on_tests(prog, consts, n, [(100,)])
        self.assertEqual(got[0], 124)

    def test_i8_gep_scale_one_is_pure_add(self):
        prog, consts, n = parse_ll(
            "define i64 @f(ptr %p, i64 %i) {\n"
            "  %q = getelementptr i8, ptr %p, i64 %i\n"
            "  %r = ptrtoint ptr %q to i64\n"
            "  ret i64 %r\n"
            "}\n")
        self.assertEqual(prog, [("add", 0, 1, 0, 0)])
        validate_regs(prog, consts, n)


class TestConvAfterBin(unittest.TestCase):
    """Fix 0.5.3 : conv/freeze après un bin (use-before-def pass 1)."""

    def test_trunc_zext_after_add(self):
        prog, consts, n = parse_ll(
            "define i64 @f(i64 %x) {\n"
            "  %a = add i64 %x, 1\n"
            "  %t = trunc i64 %a to i32\n"
            "  %r = zext i32 %t to i64\n"
            "  ret i64 %r\n"
            "}\n")
        validate_regs(prog, consts, n)
        got = prog_on_tests(prog, consts, n, [(0xFFFFFFFF,)])
        self.assertEqual(got[0], 0)


class TestGepFailClosed(unittest.TestCase):
    """Refus explicites, jamais approximés."""

    def _refuse(self, text, frag):
        with self.assertRaises(ValueError) as cm:
            parse_ll(text)
        self.assertIn(frag, str(cm.exception))

    def test_arithmetic_on_pointer(self):
        self._refuse(
            "define i64 @f(ptr %p, i64 %i) {\n"
            "  %q = getelementptr i32, ptr %p, i64 %i\n"
            "  %r = add i64 %q, 1\n"
            "  ret i64 %r\n"
            "}\n",
            "arithmétique directe sur un pointeur")

    def test_ret_pointer_rejected(self):
        self._refuse(
            "define i64 @f(ptr %p) {\n"
            "  ret ptr %p\n"
            "}\n",
            "ret ptr %p")

    def test_struct_layout_undeterminable(self):
        self._refuse(
            "define i64 @f(ptr %p, i64 %i) {\n"
            "  %q = getelementptr { i32, i64 }, ptr %p, i64 0, i64 1\n"
            "  %r = ptrtoint ptr %q to i64\n"
            "  ret i64 %r\n"
            "}\n",
            "non déterminable")

    def test_non_pointer_base(self):
        self._refuse(
            "define i64 @f(i64 %x) {\n"
            "  %q = getelementptr i32, i64 %x, i64 1\n"
            "  %r = ptrtoint ptr %q to i64\n"
            "  ret i64 %r\n"
            "}\n",
            "n'est pas un pointeur")

    def test_non_i64_index(self):
        self._refuse(
            "define i64 @f(ptr %p, i32 %i) {\n"
            "  %q = getelementptr i32, ptr %p, i64 %i\n"
            "  %r = ptrtoint ptr %q to i64\n"
            "  ret i64 %r\n"
            "}\n",
            "seuls les indices i64")

    def test_freeze_pointer(self):
        self._refuse(
            "define i64 @f(ptr %p, ptr %q) {\n"
            "  %c = icmp eq ptr %p, %q\n"
            "  %r = freeze ptr %p\n"
            "  %v = ptrtoint ptr %r to i64\n"
            "  ret i64 %v\n"
            "}\n",
            "freeze")

    def test_use_before_def(self):
        self._refuse(
            "define i64 @f(ptr %p, i64 %i) {\n"
            "  %q2 = getelementptr i32, ptr %q, i64 %i\n"
            "  %r = ptrtoint ptr %q2 to i64\n"
            "  ret i64 %r\n"
            "}\n",
            "n'est pas un pointeur connu")


if __name__ == "__main__":
    unittest.main()
