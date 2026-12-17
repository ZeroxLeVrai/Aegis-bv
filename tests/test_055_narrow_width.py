"""Tests 0.5.6 — abaissage FIDÈLE des largeurs i8/i16/i32.

Convention de représentation : valeur iN = zero-extend 64 bits (dans
[0, 2^w)). Fidélité : masquage d'ENTRÉE des paramètres iN, constantes
masquées à la largeur (invariant V17 : collectées en passe 1), masque de
SORTIE des ops non fermées sur [0, 2^w) (add/sub/mul/shl). Les opérations
non modélisées restent REFUSÉES explicitement : i128 (ne tient pas dans
l'IR interne 64 bits), `ashr iN` (extension de signe arithmétique) et
`icmp signé iN`. Un refus n'est jamais masqué ; un abaissage n'est jamais
infidèle.
"""
import os
import sys
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
for _p in (ROOT, os.path.join(ROOT, "aegis_bv")):
    if _p not in sys.path:
        sys.path.insert(0, _p)

from frontend import ll_narrow_types, ll_unfaithful_reason, scan_ll_blocks  # noqa: E402
from ir import prog_on_tests  # noqa: E402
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

ASHR32_LL = """\\
define dso_local i32 @s32(i32 noundef %0) {
  %3 = ashr i32 %0, 3
  ret i32 %3
}
"""

ICMP_SLT32_LL = """\\
define dso_local i32 @c32(i32 noundef %0, i32 noundef %1) {
  %3 = icmp slt i32 %0, %1
  %4 = select i1 %3, i32 1, i32 0
  ret i32 %4
}
"""

ICMP_ULT32_LL = """\\
define dso_local i32 @c32u(i32 noundef %0, i32 noundef %1) {
  %3 = icmp ult i32 %0, 10
  %4 = select i1 %3, i32 1, i32 0
  ret i32 %4
}
"""

I128_LL = """\\
define dso_local i128 @h128(i128 noundef %0) {
  %3 = mul i128 %0, 3
  ret i128 %3
}
"""

TRUNC128_LL = """\\
define dso_local i64 @t128(i64 noundef %0) {
  %3 = zext i64 %0 to i128
  %4 = trunc i128 %3 to i64
  ret i64 %4
}
"""


class TestNarrowWidthFaithfulLowering(unittest.TestCase):
    def test_i32_mul_extracted_with_masks(self):
        blocks, skipped = scan_ll_blocks(M32_LL)
        self.assertEqual(skipped, [])
        self.assertEqual(len(blocks), 1)
        prog = blocks[0]["prog"]
        ands = [i for i in prog if i[0] == "and"]
        self.assertGreaterEqual(len(ands), 2,
                                "masque d'entrée + masque de sortie attendus")

    def test_i32_mul_semantics_exact(self):
        blocks, _ = scan_ll_blocks(M32_LL)
        b = blocks[0]
        prog, consts, n = b["prog"], b["consts"], b["n_inputs"]
        tests = [(0,), (1,), (2 ** 31,), (2 ** 32 - 1,), (123456789,)]
        got = prog_on_tests(prog, consts, n, tests)
        for (x,), g in zip(tests, got):
            want = (x * (-2057702213 & 0xFFFFFFFF)) & 0xFFFFFFFF
            self.assertEqual(g, want, f"mul i32 infidèle pour x={x}")

    def test_i32_sub_wraps_like_llvm(self):
        src = ("define dso_local i32 @s(i32 noundef %0) {\n"
               "  %3 = sub i32 %0, 7\n"
               "  ret i32 %3\n"
               "}\n")
        blocks, _ = scan_ll_blocks(src)
        b = blocks[0]
        tests = [(0,), (5,), (2 ** 32 - 1,)]
        got = prog_on_tests(b["prog"], b["consts"], b["n_inputs"], tests)
        for (x,), g in zip(tests, got):
            self.assertEqual(g, (x - 7) & 0xFFFFFFFF)

    def test_i32_and_or_closed_no_result_mask_needed(self):
        src = ("define dso_local i32 @a(i32 noundef %0, i32 noundef %1) {\n"
               "  %3 = and i32 %0, 255\n"
               "  %4 = or i32 %3, %1\n"
               "  ret i32 %4\n"
               "}\n")
        blocks, _ = scan_ll_blocks(src)
        b = blocks[0]
        tests = [(0, 2 ** 32 - 1), (2 ** 31, 2 ** 31), (4095, 1)]
        got = prog_on_tests(b["prog"], b["consts"], b["n_inputs"], tests)
        for (x, y), g in zip(tests, got):
            self.assertEqual(g, ((x & 255) | y) & 0xFFFFFFFF)

    def test_i32_shl_result_masked(self):
        src = ("define dso_local i32 @s(i32 noundef %0) {\n"
               "  %3 = shl i32 %0, 3\n"
               "  ret i32 %3\n"
               "}\n")
        blocks, _ = scan_ll_blocks(src)
        b = blocks[0]
        tests = [(1,), (2 ** 30,), (2 ** 32 - 1,)]
        got = prog_on_tests(b["prog"], b["consts"], b["n_inputs"], tests)
        for (x,), g in zip(tests, got):
            self.assertEqual(g, (x << 3) & 0xFFFFFFFF)

    def test_i32_shl_amount_out_of_range_refused(self):
        src = ("define dso_local i32 @s(i32 noundef %0) {\n"
               "  %3 = shl i32 %0, 32\n"
               "  ret i32 %3\n"
               "}\n")
        blocks, skipped = scan_ll_blocks(src)
        self.assertEqual(blocks, [])
        self.assertEqual(len(skipped), 1)
        self.assertIn("poison", skipped[0]["reason"])

    def _s32(self, x):
        x &= 0xFFFFFFFF
        return x - (1 << 32) if x >= (1 << 31) else x

    def test_ashr_i32_extracted_and_faithful(self):
        # 0.5.7 — ashr i32 abaissé fidèlement (sext trick + ashr 64 +
        # masque) : le motif w bits est exactement ashr signé 32 bits.
        blocks, skipped = scan_ll_blocks(ASHR32_LL)
        self.assertEqual(skipped, [])
        self.assertEqual(len(blocks), 1)
        b = blocks[0]
        tests = [(0,), (7,), (8,), (1 << 31,), ((1 << 31) + 7,),
                 (2 ** 32 - 1,), (2 ** 32 - 8,)]
        got = prog_on_tests(b["prog"], b["consts"], b["n_inputs"], tests)
        for (x,), g in zip(tests, got):
            self.assertEqual(g, (self._s32(x) >> 3) & 0xFFFFFFFF,
                             f"x={x:#x}")

    def test_icmp_slt_i32_extracted_and_faithful(self):
        # 0.5.7 — icmp slt i32 abaissé fidèlement (sext des deux
        # opérandes + icmpslt 64 bits) : comparaison SIGNÉE exacte.
        blocks, skipped = scan_ll_blocks(ICMP_SLT32_LL)
        self.assertEqual(skipped, [])
        self.assertEqual(len(blocks), 1)
        b = blocks[0]
        tests = [(5, 9), (9, 5), (2 ** 32 - 1, 5), (5, 2 ** 32 - 1),
                 ((1 << 31) - 1, 1 << 31), (1 << 31, (1 << 31) - 1),
                 (0, 0), (2 ** 31, 2 ** 31)]
        got = prog_on_tests(b["prog"], b["consts"], b["n_inputs"], tests)
        for (x, y), g in zip(tests, got):
            self.assertEqual(g, 1 if self._s32(x) < self._s32(y) else 0,
                             f"x={x:#x} y={y:#x}")

    def test_icmp_ult_i32_extracted_and_faithful(self):
        blocks, skipped = scan_ll_blocks(ICMP_ULT32_LL)
        self.assertEqual(skipped, [])
        self.assertEqual(len(blocks), 1)
        b = blocks[0]
        tests = [(0,), (9,), (10,), (2 ** 32 - 1,)]
        got = prog_on_tests(b["prog"], b["consts"], b["n_inputs"], tests)
        for (x,), g in zip(tests, got):
            self.assertEqual(g, 1 if x < 10 else 0)

    def test_i128_refused(self):
        blocks, skipped = scan_ll_blocks(I128_LL)
        self.assertEqual(blocks, [])
        self.assertEqual(len(skipped), 1)
        self.assertIn("i128", skipped[0]["reason"])

    def test_i128_conversion_refused(self):
        blocks, skipped = scan_ll_blocks(TRUNC128_LL)
        self.assertEqual(blocks, [])
        self.assertEqual(len(skipped), 1)
        self.assertIn("i128", skipped[0]["reason"])

    def test_i64_unchanged(self):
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

    def test_unfaithful_reason_scope(self):
        self.assertIsNone(ll_unfaithful_reason("  %a = add i32 %x, %y\n"))
        self.assertIsNone(ll_unfaithful_reason("  %a = add i64 %x, %y\n"))
        self.assertIsNone(ll_unfaithful_reason("  %x = load i32, ptr %p\n"))
        self.assertIsNone(ll_unfaithful_reason("  %a = ashr i32 %x, 3\n"),
                          "ashr i32 abaissé fidèlement depuis 0.5.7")
        self.assertIsNone(ll_unfaithful_reason(
            "  %c = icmp slt i32 %x, %y\n"),
            "icmp signé i32 abaissé fidèlement depuis 0.5.7")
        self.assertIn("i128", ll_unfaithful_reason("  %a = mul i128 %x, 3\n"))
        self.assertIsNone(ll_unfaithful_reason("  %a = ashr i64 %x, 3\n"))

    def test_classify_function_reports_largeur(self):
        body = ASHR32_LL.split("{", 1)[1]
        self.assertIsNone(classify_function(body),
                          "ashr i32 abaissé fidèlement : plus un rejet")
        body_m32 = M32_LL.split("{", 1)[1]
        self.assertIsNone(classify_function(body_m32),
                          "mul i32 est abaissé fidèlement : plus un rejet")
        body128 = I128_LL.split("{", 1)[1]
        self.assertEqual(classify_function(body128), "largeur")
        body64 = M64_LL.split("{", 1)[1]
        self.assertIsNone(classify_function(body64))

    def test_tracker_includes_largeur(self):
        funcs = [{"name": "s32", "file": "t.ll", "line": 1,
                  "reason": "largeur", "blocks": [], "skips": []}]
        t = tracker(funcs)
        self.assertEqual(t["largeur"]["functions"], ["s32"])


if __name__ == "__main__":
    unittest.main()
