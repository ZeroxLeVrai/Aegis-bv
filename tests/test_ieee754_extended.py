import math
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

from ieee754 import IEEESemantics, _round_sqrt_ratio  # noqa: E402


def f32_bits(value):
    try:
        return struct.unpack("<I", struct.pack("<f", value))[0]
    except OverflowError:
        return 0x7F800000 if value >= 0 else 0xFF800000


def f32_value(bits):
    return struct.unpack("<f", struct.pack("<I", bits))[0]


def f64_bits(value):
    return struct.unpack("<Q", struct.pack("<d", value))[0]


def f64_value(bits):
    return struct.unpack("<d", struct.pack("<Q", bits))[0]


class TestExtendedIEEESemantics(unittest.TestCase):
    def test_sub_and_div_special_values(self):
        sem = IEEESemantics(32)
        one = f32_bits(1.0)
        minus_one = f32_bits(-1.0)
        inf = 0x7F800000
        minus_inf = 0xFF800000
        self.assertEqual(sem.sub(one, one), 0)
        self.assertEqual(sem.sub(0, 0x80000000), 0)
        self.assertEqual(sem.sub(0x80000000, 0), 0x80000000)
        self.assertEqual(sem.div(one, 0), inf)
        self.assertEqual(sem.div(minus_one, 0), minus_inf)
        self.assertEqual(sem.div(0, 0), sem.canonical_nan)
        self.assertEqual(sem.div(inf, inf), sem.canonical_nan)
        self.assertEqual(sem.div(one, inf), 0)
        self.assertEqual(sem.div(minus_one, inf), 0x80000000)
        self.assertEqual(sem.div(inf, 0), inf)

    def test_sqrt_special_values_and_subnormals(self):
        sem = IEEESemantics(32)
        self.assertEqual(sem.sqrt(0x80000000), 0x80000000)
        self.assertEqual(sem.sqrt(f32_bits(-1.0)), sem.canonical_nan)
        self.assertEqual(sem.sqrt(0x7F800000), 0x7F800000)
        self.assertEqual(sem.sqrt(0xFF800000), sem.canonical_nan)
        self.assertEqual(sem.sqrt(f32_bits(4.0)), f32_bits(2.0))
        tiny = f32_bits(2.0 ** -149)
        self.assertEqual(sem.sqrt(tiny), f32_bits(math.sqrt(f32_value(tiny))))
        tiny64 = f64_bits(2.0 ** -1074)
        sem64 = IEEESemantics(64)
        self.assertEqual(sem64.sqrt(tiny64),
                         f64_bits(math.sqrt(f64_value(tiny64))))

    def test_hypot_special_values_and_differential(self):
        sem = IEEESemantics(32)
        self.assertEqual(sem.hypot(f32_bits(3.0), f32_bits(4.0)),
                         f32_bits(5.0))
        self.assertEqual(sem.hypot(f32_bits(-3.0), f32_bits(4.0)),
                         f32_bits(5.0))
        self.assertEqual(sem.hypot(0x7F800000, sem.canonical_nan), 0x7F800000)
        self.assertEqual(sem.hypot(sem.canonical_nan, f32_bits(1.0)),
                         sem.canonical_nan)
        self.assertEqual(sem.hypot(0, 0x80000000), 0)
        tiny = f32_bits(2.0 ** -149)
        self.assertEqual(sem.hypot(tiny, 0), tiny)
        rng = random.Random(0x67)
        for _ in range(100):
            left_bits = rng.getrandbits(32)
            right_bits = rng.getrandbits(32)
            left = f32_value(left_bits)
            right = f32_value(right_bits)
            if math.isfinite(left) and math.isfinite(right):
                self.assertEqual(sem.hypot(left_bits, right_bits),
                                 f32_bits(math.hypot(left, right)))
        sem64 = IEEESemantics(64)
        rng64 = random.Random(0x68)
        for _ in range(100):
            left_bits = rng64.getrandbits(64)
            right_bits = rng64.getrandbits(64)
            left = f64_value(left_bits)
            right = f64_value(right_bits)
            if math.isfinite(left) and math.isfinite(right):
                self.assertEqual(sem64.hypot(left_bits, right_bits),
                                 f64_bits(math.hypot(left, right)))

    def test_sqrt_midpoint_rounding_is_ties_to_even(self):
        self.assertEqual(_round_sqrt_ratio(9, 4), 2)
        self.assertEqual(_round_sqrt_ratio(25, 4), 2)
        self.assertEqual(_round_sqrt_ratio(49, 4), 4)

    def test_binary32_differential(self):
        sem = IEEESemantics(32)
        rng = random.Random(0x32A7)
        for _ in range(150):
            left_bits = rng.getrandbits(32)
            right_bits = rng.getrandbits(32)
            left = f32_value(left_bits)
            right = f32_value(right_bits)
            if not math.isfinite(left) or not math.isfinite(right):
                continue
            self.assertEqual(sem.sub(left_bits, right_bits),
                             f32_bits(left - right))
            if right != 0:
                try:
                    expected = left / right
                except OverflowError:
                    continue
                self.assertEqual(sem.div(left_bits, right_bits),
                                 f32_bits(expected))
            if left >= 0:
                self.assertEqual(sem.sqrt(left_bits),
                                 f32_bits(math.sqrt(left)))

    def test_binary64_differential(self):
        sem = IEEESemantics(64)
        rng = random.Random(0x64A7)
        for _ in range(250):
            left_bits = rng.getrandbits(64)
            right_bits = rng.getrandbits(64)
            left = f64_value(left_bits)
            right = f64_value(right_bits)
            if not math.isfinite(left) or not math.isfinite(right):
                continue
            self.assertEqual(sem.sub(left_bits, right_bits),
                             f64_bits(left - right))
            if right != 0:
                try:
                    expected = left / right
                except OverflowError:
                    continue
                self.assertEqual(sem.div(left_bits, right_bits),
                                 f64_bits(expected))
            if left >= 0:
                self.assertEqual(sem.sqrt(left_bits),
                                 f64_bits(math.sqrt(left)))


if __name__ == "__main__":
    unittest.main()
