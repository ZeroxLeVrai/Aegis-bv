"""Tests 0.5.5 — garde fail-closed largeur : les opérations scalaires
iN ≠ i64 sont refusées, jamais abaissées silencieusement en 64 bits.

L'IR interne est 64 bits ; seules les conversions scalaires (zext/trunc/
sext) sont masquées fidèlement (0.4.1). Un `mul i32` abaissé sans masque
produirait un programme interne DIFFÉRENT du programme LLVM source — la
preuve Lean porterait sur autre chose. Refus explicite obligatoire.
"""
import os
import sys
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
for _p in (ROOT, os.path.join(ROOT, "aegis_bv")):
    if _p not in sys.path:
        sys.path.insert(0, _p)

from frontend import ll_narrow_reason, ll_narrow_types, scan_ll_blocks  # noqa: E402
from benchmarks.spec_extract import classify_function, tracker  # noqa: E402

M32_LL = """\\
define dso_local i32 @m32(i32 noundef %0) {
  %3 = mul i32 %0, -2057702213
  ret i32 %3
}
"""

M64_LL = """\\
define dso_local i64 @m64(i64 noundef %0) {
  %3 = mul i64 %0, -2057702213
  ret i64 %3
}
"""


class TestNarrowWidthGuard(unittest.TestCase):
    def test_i32_mul_lowered_is_not_faithful(self):
        blocks, _ = scan_ll_blocks(M32_LL)
        self.assertEqual(blocks, [])

    def test_i32_mul_skipped_with_explicit_reason(self):
        _, skipped = scan_ll_blocks(M32_LL)
        self.assertEqual(len(skipped), 1)
        self.assertIn("i32", skipped[0]["reason"])
        self.assertIn("fidèlement", skipped[0]["reason"])

    def test_i64_mul_still_extracts(self):
        blocks, skipped = scan_ll_blocks(M64_LL)
        self.assertEqual(len(blocks), 1)
        self.assertEqual(skipped, [])

    def test_conversions_still_allowed(self):
        src = ("define dso_local i64 @c(i32 noundef %0) {\n"
               "  %3 = zext i32 %0 to i64\n"
               "  %4 = add i64 %3, 1\n"
               "  ret i64 %4\n"
               "}\n")
        blocks, skipped = scan_ll_blocks(src)
        self.assertEqual(len(blocks), 1)
        self.assertEqual(skipped, [])

    def test_narrow_types_detection(self):
        self.assertEqual(ll_narrow_types("%a = add nsw i32 %x, %y"),
                         ["i32"])
        self.assertEqual(ll_narrow_types("%a = mul i64 %x, 3"), ["i64"])
        self.assertEqual(ll_narrow_types("%c = icmp ult i32 %x, %y"),
                         ["i32"])
        self.assertEqual(ll_narrow_types("%c = icmp eq ptr %p, %q"), [])
        self.assertEqual(
            ll_narrow_types("%r = select i1 %c, i32 %x, i32 %y"),
            ["i32", "i32"])
        self.assertEqual(ll_narrow_types("ret i64 %x"), [])

    def test_narrow_reason_message(self):
        self.assertIn("i32", ll_narrow_reason("  %a = add i32 %x, %y\\n"))
        self.assertIsNone(ll_narrow_reason("  %a = add i64 %x, %y\\n"))
        self.assertIsNone(ll_narrow_reason("  %x = load i32, ptr %p\\n"))

    def test_classify_function_reports_largeur(self):
        body = M32_LL.split("{", 1)[1]
        self.assertEqual(classify_function(body), "largeur")
        body64 = M64_LL.split("{", 1)[1]
        self.assertIsNone(classify_function(body64))

    def test_tracker_includes_largeur(self):
        funcs = [{"name": "m32", "file": "t.ll", "line": 1,
                  "reason": "largeur", "blocks": [], "skips": []}]
        t = tracker(funcs)
        self.assertEqual(t["largeur"]["functions"], ["m32"])


if __name__ == "__main__":
    unittest.main()
