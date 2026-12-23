import os
import random
import shutil
import sys
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
AEGIS = os.path.join(ROOT, "aegis_bv")
for path in (AEGIS, ROOT):
    if path not in sys.path:
        sys.path.insert(0, path)

from ieee754 import exact_add_model, exact_mul_model, reference_binary_op
from ieee754_lean import collect_candidates, ieee754_pass


HAVE_LEAN = shutil.which("lean") is not None


class TestExactIEEEsModels(unittest.TestCase):
    def test_model_matches_independent_reference(self):
        rng = random.Random(0x1EE754)
        for width in (16, 32):
            for _ in range(250):
                left = rng.getrandbits(width)
                right = rng.getrandbits(width)
                for op, model in (("add", exact_add_model),
                                  ("mul", exact_mul_model)):
                    result = model(width, left, right)
                    if result is not None:
                        self.assertEqual(
                            result, reference_binary_op(width, op, left, right),
                            (width, op, hex(left), hex(right)))

    def test_non_exact_and_non_normal_cases_are_refused(self):
        self.assertIsNone(exact_add_model(32, 0x3F800000, 0x40000000))
        self.assertIsNone(exact_add_model(32, 0x3F800001, 0x3F800000))
        self.assertIsNone(exact_mul_model(32, 0x3F800001, 0x3F800001))
        self.assertIsNone(exact_mul_model(16, 0, 0x3C00))
        self.assertIsNone(exact_mul_model(16, 0x7C00, 0x3C00))


class TestIEEELowering(unittest.TestCase):
    def test_failed_certificate_keeps_original(self):
        text = ("define float @f(float %x) {\n"
                "  %a = fadd float 1.0, 1.0\n"
                "  ret float %a\n"
                "}\n")
        def reject(_code, names):
            return {name: ("FAIL", "injected", 0.0) for name in names}
        out, report = ieee754_pass(text, certifier=reject)
        self.assertEqual(out, text)
        self.assertEqual(report["rewritten"], 0)
        self.assertEqual(report["status"], "FAIL")

    def test_unsupported_float_forms_are_not_candidates(self):
        text = ("define float @f(float %x) {\n"
                "  %a = fadd float 1.0, 2.0\n"
                "  %b = fmul float 1.0000001192092896, 1.0000001192092896\n"
                "  %c = fadd double 1.0, 1.0\n"
                "  ret float %a\n"
                "}\n")
        self.assertEqual(collect_candidates(text), [])

    def test_fneg_instruction_is_lowered(self):
        text = ("define float @f(float %x) {\n"
                "  %a = fneg float %x\n"
                "  ret float %a\n"
                "}\n")
        candidates = collect_candidates(text)
        self.assertEqual([c["kind"] for c in candidates], ["fneg"])
        self.assertIn("xor i32", candidates[0]["replacement"])

    def test_non_exact_decimal_constants_are_not_candidates(self):
        for constant in ("0.1", "1.0000001192092896"):
            text = ("define float @f() {\n"
                    f"  %a = fadd float {constant}, {constant}\n"
                    "  ret float %a\n"
                    "}\n")
            self.assertEqual(collect_candidates(text), [], constant)

    @unittest.skipUnless(HAVE_LEAN, "Lean 4.28 absent")
    def test_lean_certified_bitwise_and_exact_arithmetic(self):
        text = """declare half @llvm.fabs.f16(half)
declare float @llvm.fneg.f32(float)
declare double @llvm.copysign.f64(double, double)
define half @h(half %x) {
  %a = call half @llvm.fabs.f16(half %x)
  %b = fneg half %a
  %c = fadd half 1.0, 1.0
  %d = fmul half 0xH1E00, 0xH2200
  ret half %b
}
define float @f(float %x, float %y) {
  %a = call float @llvm.fneg.f32(float %x)
  %b = fadd float 1.0, 1.0
  %c = fmul float 2.75, 2.0
  ret float %a
}
define double @g(double %x, double %y) {
  %r = call double @llvm.copysign.f64(double %x, double %y)
  ret double %r
}
"""
        out, report = ieee754_pass(text)
        self.assertEqual(report["status"], "OK", report)
        self.assertEqual(report["rewritten"], 8)
        self.assertTrue(all(status == "OK" for status in report["proofs"].values()))
        self.assertNotIn("@llvm.fabs.f16(half %x)", out)
        self.assertNotIn("fneg half", out)
        self.assertIn("bitcast i16", out)
        self.assertIn("bitcast i64", out)

    @unittest.skipUnless(HAVE_LEAN, "Lean 4.28 absent")
    def test_exponent_edge_certificates(self):
        text = ("define half @h(half %x) {\n"
                "  %a = fmul half 0xH1E00, 0xH2200\n"
                "  ret half %a\n"
                "}\n"
                "define float @f(float %x) {\n"
                "  %a = fmul float 0x1fc00000, 0x20400000\n"
                "  ret float %a\n"
                "}\n")
        out, report = ieee754_pass(text)
        self.assertEqual(report["status"], "OK", report)
        self.assertEqual(report["rewritten"], 2)
        self.assertIn("bitcast i16 1152 to half", out)
        self.assertIn("bitcast i32 9437184 to float", out)


if __name__ == "__main__":
    unittest.main()
