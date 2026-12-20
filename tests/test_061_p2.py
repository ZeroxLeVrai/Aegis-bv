"""Tests 0.6.1 P2 — instructions BMI2 (pext/pdep/bzhi) dans ir.py et
coalescing mémoire non aligné (forme (64,2) + noalias) dans mem_vec.py."""

import os
import sys
import unittest

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)),
                                "..", "aegis_bv"))

import ir
import mem_vec


class TestBMI2Ops(unittest.TestCase):
    """P2.2 — pext/pdep/bzhi : sémantique, coûts, arité."""

    def test_pext_eval(self):
        # pext extrait les bits de a aux positions où mask a des 1,
        # packés vers la droite.
        # a = 0b11010110, mask = 0b01010101 (positions 0,2,4,6)
        # bit0=0, bit2=1, bit4=1, bit6=1 → résultat = 0b1110 = 14
        r = ir.ir_eval("pext", 0b11010110, 0b01010101, width=8)
        self.assertEqual(r, 0b1110)

    def test_pdep_eval(self):
        # pdep dépose les bits bas de a aux positions où mask a des 1.
        # a = 0b00001111, mask = 0b10101010 → résultat = 0b10101010
        r = ir.ir_eval("pdep", 0b00001111, 0b10101010, width=8)
        self.assertEqual(r, 0b10101010)

    def test_bzhi_eval(self):
        # bzhi zero les bits >= idx
        self.assertEqual(ir.ir_eval("bzhi", 0xFF, 4, width=8), 0x0F)
        self.assertEqual(ir.ir_eval("bzhi", 0xFF, 0, width=8), 0)
        self.assertEqual(ir.ir_eval("bzhi", 0xFF, 8, width=8), 0xFF)
        self.assertEqual(ir.ir_eval("bzhi", 0xFF, 100, width=8), 0xFF)

    def test_bmi2_in_ops(self):
        for op in ("pext", "pdep", "bzhi"):
            self.assertIn(op, ir.OPS)
            self.assertIn(op, ir.SCALAR_OPS)
            self.assertIn(op, ir.BMI2_OPS)
            self.assertEqual(ir.OP_ARITY[op], 2)

    def test_bmi2_costs(self):
        self.assertEqual(ir.OP_COST["pext"], 3)
        self.assertEqual(ir.OP_COST["pdep"], 3)
        self.assertEqual(ir.OP_COST["bzhi"], 1)

    def test_bmi2_64bit(self):
        # Test sur 64 bits
        a = 0xFFFFFFFFFFFFFFFF
        mask = 0xFFFFFFFF00000000  # bits 32-63
        r = ir.ir_eval("pext", a, mask, width=64)
        self.assertEqual(r, 0xFFFFFFFF)  # 32 bits de poids fort packés
        r2 = ir.ir_eval("pdep", 0xFFFFFFFF, mask, width=64)
        self.assertEqual(r2, mask)


class TestMemVecNonAligned(unittest.TestCase):
    """P2.3 — coalescing mémoire : forme (64,2) et noalias → align 1."""

    def test_shape_64_2_registered(self):
        self.assertIn((64, 2), mem_vec.SHAPES)
        self.assertEqual(mem_vec._shape_align(64, 2), 8)
        self.assertEqual(mem_vec._shape_vector(64, 2), "<2 x i64>")

    def test_noalias_params_detection(self):
        line = "define i64 @f(ptr noalias %p, i64 %k) {"
        self.assertEqual(mem_vec._noalias_params(line), {"%p"})
        line2 = "define i64 @f(ptr %p, i64 %k) {"
        self.assertEqual(mem_vec._noalias_params(line2), set())
        line3 = "define ptr @f(ptr noalias noundef %p, ptr %q) {"
        self.assertEqual(mem_vec._noalias_params(line3), {"%p"})

    def test_64_2_with_align8_detected(self):
        sample = """define i64 @f(ptr align 8 %p, i64 %k) {
entry:
  %p0 = getelementptr inbounds i64, ptr %p, i64 0
  %p1 = getelementptr inbounds i64, ptr %p, i64 1
  %a0 = load i64, ptr %p0
  %a1 = load i64, ptr %p1
  %r0 = add i64 %a0, %k
  %r1 = add i64 %a1, %k
  store i64 %r0, ptr %p0
  store i64 %r1, ptr %p1
  ret i64 0
}
"""
        groups = mem_vec.find_fusable_groups(sample)
        self.assertEqual(len(groups), 1)
        g = groups[0]
        self.assertEqual(g["elem_bits"], 64)
        self.assertEqual(g["lanes"], 2)
        self.assertEqual(g["align"], 8)

    def test_noalias_relaxes_align(self):
        sample = """define i64 @f(ptr noalias %p, i64 %k) {
entry:
  %p0 = getelementptr inbounds i64, ptr %p, i64 0
  %p1 = getelementptr inbounds i64, ptr %p, i64 1
  %a0 = load i64, ptr %p0
  %a1 = load i64, ptr %p1
  %r0 = add i64 %a0, %k
  %r1 = add i64 %a1, %k
  store i64 %r0, ptr %p0
  store i64 %r1, ptr %p1
  ret i64 0
}
"""
        groups = mem_vec.find_fusable_groups(sample)
        self.assertEqual(len(groups), 1,
                         "noalias doit relâcher l'exigence d'alignement")
        self.assertEqual(groups[0]["align"], 1)

    def test_noalign_no_noalias_rejected(self):
        sample = """define i64 @f(ptr %p, i64 %k) {
entry:
  %p0 = getelementptr inbounds i64, ptr %p, i64 0
  %p1 = getelementptr inbounds i64, ptr %p, i64 1
  %a0 = load i64, ptr %p0
  %a1 = load i64, ptr %p1
  %r0 = add i64 %a0, %k
  %r1 = add i64 %a1, %k
  store i64 %r0, ptr %p0
  store i64 %r1, ptr %p1
  ret i64 0
}
"""
        groups = mem_vec.find_fusable_groups(sample)
        self.assertEqual(len(groups), 0,
                         "Sans align prouvé ni noalias, refus fail-closed")

    def test_existing_shapes_still_work(self):
        """Régression : les formes historiques doivent continuer."""
        sample = """define i32 @f(ptr align 16 %p, i32 %k) {
entry:
  %p0 = getelementptr inbounds i32, ptr %p, i64 0
  %p1 = getelementptr inbounds i32, ptr %p, i64 1
  %p2 = getelementptr inbounds i32, ptr %p, i64 2
  %p3 = getelementptr inbounds i32, ptr %p, i64 3
  %a0 = load i32, ptr %p0
  %a1 = load i32, ptr %p1
  %a2 = load i32, ptr %p2
  %a3 = load i32, ptr %p3
  %r0 = add i32 %a0, %k
  %r1 = add i32 %a1, %k
  %r2 = add i32 %a2, %k
  %r3 = add i32 %a3, %k
  store i32 %r0, ptr %p0
  store i32 %r1, ptr %p1
  store i32 %r2, ptr %p2
  store i32 %r3, ptr %p3
  ret i32 0
}
"""
        groups = mem_vec.find_fusable_groups(sample)
        self.assertEqual(len(groups), 1)
        self.assertEqual(groups[0]["elem_bits"], 32)
        self.assertEqual(groups[0]["lanes"], 4)


if __name__ == "__main__":
    unittest.main()
