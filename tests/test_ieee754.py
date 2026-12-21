import os
import random
import struct
import sys
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
AEGIS = os.path.join(ROOT, "aegis_bv")
for _p in (AEGIS, ROOT):
    if _p not in sys.path:
        sys.path.insert(0, _p)

from ieee754 import IEEESemantics  # noqa: E402


def f32_bits(value):
    return struct.unpack("<I", struct.pack("<f", value))[0]


def f32_value(bits):
    return struct.unpack("<f", struct.pack("<I", bits))[0]


def f64_bits(value):
    return struct.unpack("<Q", struct.pack("<d", value))[0]


def f64_value(bits):
    return struct.unpack("<d", struct.pack("<Q", bits))[0]


class TestIEEESemantics(unittest.TestCase):
    def test_special_values_and_signed_zero(self):
        sem = IEEESemantics(32)
        self.assertEqual(sem.add(0, 0x80000000), 0)
        self.assertEqual(sem.add(0x80000000, 0x80000000), 0x80000000)
        self.assertEqual(sem.add(0x3F800000, 0xBF800000), 0)
        self.assertEqual(sem.add(0x7F800000, 0xFF800000),
                         sem.canonical_nan)
        self.assertEqual(sem.mul(0x7F800000, 0), sem.canonical_nan)
        self.assertEqual(sem.mul(0x80000000, 0xBF800000), 0)
        self.assertEqual(sem.mul(0x7F800000, 0x3F800000), 0x7F800000)

    def test_subnormal_and_overflow(self):
        sem = IEEESemantics(32)
        tiny = f32_bits(2.0 ** -149)
        self.assertEqual(sem.add(tiny, tiny), f32_bits(2.0 ** -148))
        self.assertEqual(sem.add(0x7F7FFFFF, 0x7F7FFFFF), 0x7F800000)
        self.assertEqual(sem.add(0x00800000, 0x80000000), 0x00800000)

    def test_fma_has_one_rounding_binary32(self):
        sem = IEEESemantics(32)
        left = f32_bits(1.0 + 2.0 ** -23)
        right = f32_bits(1.0 - 2.0 ** -23)
        addend = f32_bits(-1.0)
        expected = f32_bits(-(2.0 ** -46))
        self.assertEqual(sem.fma(left, right, addend), expected)
        separate = sem.add(sem.mul(left, right), addend)
        self.assertNotEqual(separate, expected)

    def test_fma_has_one_rounding_binary64(self):
        sem = IEEESemantics(64)
        left = f64_bits(1.0 + 2.0 ** -52)
        right = f64_bits(1.0 - 2.0 ** -52)
        addend = f64_bits(-1.0)
        expected = f64_bits(-(2.0 ** -104))
        self.assertEqual(sem.fma(left, right, addend), expected)

    def test_integer_conversion_ties_to_even(self):
        sem = IEEESemantics(32)
        self.assertEqual(sem.from_int(2 ** 24 + 1), f32_bits(2 ** 24))
        self.assertEqual(sem.from_int(2 ** 24 + 3), f32_bits(2 ** 24 + 4))
        self.assertEqual(sem.from_int(-(2 ** 24 + 1)),
                         f32_bits(-(2 ** 24)))

    def test_binary64_add_multiply_differential(self):
        sem = IEEESemantics(64)
        rng = random.Random(0x1EE754)
        for _ in range(400):
            left_bits = rng.getrandbits(64)
            right_bits = rng.getrandbits(64)
            if (left_bits >> 52) & 0x7FF == 0x7FF:
                left_bits &= ~(0x7FF << 52)
            if (right_bits >> 52) & 0x7FF == 0x7FF:
                right_bits &= ~(0x7FF << 52)
            left = f64_value(left_bits)
            right = f64_value(right_bits)
            self.assertEqual(sem.add(left_bits, right_bits),
                             f64_bits(left + right))
            self.assertEqual(sem.mul(left_bits, right_bits),
                             f64_bits(left * right))

    def test_invalid_format_and_payload_are_refused(self):
        with self.assertRaises(ValueError):
            IEEESemantics(16)
        sem = IEEESemantics(32)
        with self.assertRaises(ValueError):
            sem.add(1 << 32, 0)
        with self.assertRaises(TypeError):
            sem.from_int(1.0)


if __name__ == "__main__":
    unittest.main()
