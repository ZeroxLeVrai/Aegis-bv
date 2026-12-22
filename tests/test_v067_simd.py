import os
import sys
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
AEGIS = os.path.join(ROOT, "aegis_bv")
for _p in (AEGIS, ROOT):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import emit_simd  # noqa: E402
import ir  # noqa: E402


def _result(width, mask):
    return {"status": "PROVED", "width": width,
            "prog": [("vperm32", 0, 1, 0, 0)], "consts": [mask],
            "hypotheses": None}


def _reference_permutation(value, mask, width):
    lanes = width // 32
    lane_mask = (1 << 32) - 1
    result = 0
    for output_lane, source_lane in enumerate(ir.vperm32_indices(mask, width)):
        source = (value >> (32 * source_lane)) & lane_mask
        result |= source << (32 * output_lane)
    return result


class TestV067SimdPermutations(unittest.TestCase):
    def test_all_128_bit_masks_match_reference(self):
        value = 0x00112233445566778899AABBCCDDEEFF
        for mask in range(256):
            self.assertEqual(ir.canonical_vperm32_mask(mask, 128), mask)
            self.assertEqual(ir.ir_eval("vperm32", value, mask, width=128),
                             _reference_permutation(value, mask, 128))

    def test_wide_lane_crossing_samples(self):
        samples = {
            256: [0x00, 0x01, 0xE4, 0x76543210, 0xFFFFFF],
            512: [0x0, 0x1, 0xE4, 0xFEDCBA9876543210,
                  (1 << 64) - 1],
        }
        for width, masks in samples.items():
            value = int("00112233445566778899AABBCCDDEEFF" *
                        (width // 128), 16)
            for mask in masks:
                self.assertEqual(ir.ir_eval("vperm32", value, mask, width=width),
                                 _reference_permutation(value, mask, width))

    def test_padding_bits_do_not_change_emission(self):
        for width, padding in ((128, 12), (256, 30), (512, 70)):
            base = _result(width, 0xE4)
            padded = _result(width, 0xE4 | (1 << padding))
            self.assertEqual(emit_simd.emit_simd_c(base, 1),
                             emit_simd.emit_simd_c(padded, 1))
            self.assertEqual(emit_simd.emit_simd_rust(base, 1),
                             emit_simd.emit_simd_rust(padded, 1))

    def test_wide_emission_uses_native_permutation_intrinsics(self):
        for width, needle in ((256, "permutevar8x32"),
                              (512, "permutexvar")):
            result = _result(width, 0xE4)
            self.assertIn(needle, emit_simd.emit_simd_c(result, 1))
            self.assertIn(needle, emit_simd.emit_simd_rust(result, 1))

    def test_invalid_masks_are_refused(self):
        for mask in (-1, True, 1.5):
            with self.assertRaises(ValueError):
                ir.vperm32_indices(mask, 128)
        with self.assertRaises(ValueError):
            ir.vperm32_indices(0, 64)
        with self.assertRaises(emit_simd.SimdEmitRefused):
            emit_simd.emit_simd_c(_result(128, -1), 1)


if __name__ == "__main__":
    unittest.main()
