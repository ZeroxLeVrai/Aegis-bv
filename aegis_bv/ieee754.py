"""Noyau de référence IEEE-754 binaire32/binaire64, arithmétique exacte.

Les entrées et sorties sont des motifs binaires non signés. Les opérations
finies sont calculées avec des rationnels exacts puis arrondies une seule
fois au pair le plus proche. Ce module est une référence de test et de
futur front-end : il ne constitue pas, à lui seul, une preuve Lean 4 et ne
change aucun verdict de l'optimiseur.
"""

from fractions import Fraction


def _pow2(exponent):
    if exponent >= 0:
        return Fraction(1 << exponent, 1)
    return Fraction(1, 1 << -exponent)


def _floor_log2(value):
    numerator = value.numerator
    denominator = value.denominator
    exponent = numerator.bit_length() - denominator.bit_length()
    if exponent >= 0:
        if numerator < (denominator << exponent):
            exponent -= 1
    elif (numerator << -exponent) < denominator:
        exponent -= 1
    return exponent


def _round_even(value):
    quotient, remainder = divmod(value.numerator, value.denominator)
    twice = 2 * remainder
    if twice > value.denominator or (twice == value.denominator
                                     and quotient & 1):
        quotient += 1
    return quotient


class IEEESemantics:
    """Sémantique bit-précise pour un format IEEE-754 donné."""

    def __init__(self, width=32):
        if width not in (32, 64):
            raise ValueError("IEEE-754 supporté : width=32 ou 64")
        self.width = width
        self.exp_bits = 8 if width == 32 else 11
        self.frac_bits = 23 if width == 32 else 52
        self.bias = (1 << (self.exp_bits - 1)) - 1
        self.emin = 1 - self.bias
        self.emax = self.bias
        self.sign_bit = 1 << (width - 1)
        self.exp_max = (1 << self.exp_bits) - 1
        self.frac_mask = (1 << self.frac_bits) - 1
        self.mask = (1 << width) - 1
        self.inf = self.exp_max << self.frac_bits
        self.canonical_nan = self.inf | (1 << (self.frac_bits - 1))

    def _check(self, bits):
        if not isinstance(bits, int) or isinstance(bits, bool) \
                or not 0 <= bits <= self.mask:
            raise ValueError("motif IEEE-754 hors du format")
        return bits

    def _decode(self, bits):
        bits = self._check(bits)
        sign = int(bool(bits & self.sign_bit))
        exponent = (bits >> self.frac_bits) & self.exp_max
        fraction = bits & self.frac_mask
        if exponent == self.exp_max:
            if fraction:
                return "nan", sign, None
            return "inf", sign, None
        if exponent == 0:
            if fraction == 0:
                return "zero", sign, Fraction(0)
            magnitude = Fraction(fraction) * _pow2(
                self.emin - self.frac_bits)
            return "finite", sign, magnitude
        significand = Fraction((1 << self.frac_bits) + fraction,
                               1 << self.frac_bits)
        magnitude = significand * _pow2(exponent - self.bias)
        return "finite", sign, magnitude

    def _encode_normal(self, sign, exponent, magnitude):
        if exponent > self.emax:
            return (sign << (self.width - 1)) | self.inf
        significand = _round_even(magnitude / _pow2(
            exponent - self.frac_bits))
        if significand == 1 << (self.frac_bits + 1):
            exponent += 1
            significand = 1 << self.frac_bits
        if exponent > self.emax:
            return (sign << (self.width - 1)) | self.inf
        exponent_field = exponent + self.bias
        fraction = significand - (1 << self.frac_bits)
        return ((sign << (self.width - 1))
                | (exponent_field << self.frac_bits) | fraction)

    def _encode(self, sign, magnitude):
        if magnitude == 0:
            return sign << (self.width - 1)
        exponent = _floor_log2(magnitude)
        if exponent < self.emin:
            quantum = _pow2(self.emin - self.frac_bits)
            significand = _round_even(magnitude / quantum)
            if significand == 0:
                return sign << (self.width - 1)
            if significand < 1 << self.frac_bits:
                return (sign << (self.width - 1)) | significand
            return self._encode_normal(sign, self.emin, magnitude)
        return self._encode_normal(sign, exponent, magnitude)

    def from_int(self, value):
        """Convertit un entier Python avec arrondi IEEE au pair le plus proche."""
        if not isinstance(value, int) or isinstance(value, bool):
            raise TypeError("from_int attend un entier")
        if value == 0:
            return 0
        return self._encode(int(value < 0), Fraction(abs(value)))

    def add(self, left, right):
        kind_a, sign_a, value_a = self._decode(left)
        kind_b, sign_b, value_b = self._decode(right)
        if "nan" in (kind_a, kind_b):
            return self.canonical_nan
        if "inf" in (kind_a, kind_b):
            if kind_a == kind_b == "inf" and sign_a != sign_b:
                return self.canonical_nan
            if kind_a == "inf":
                return (sign_a << (self.width - 1)) | self.inf
            return (sign_b << (self.width - 1)) | self.inf
        if kind_a == kind_b == "zero":
            sign = sign_a & sign_b
            return sign << (self.width - 1)
        if kind_a == "zero":
            return right
        if kind_b == "zero":
            return left
        if sign_a == sign_b:
            return self._encode(sign_a, value_a + value_b)
        if value_a > value_b:
            return self._encode(sign_a, value_a - value_b)
        if value_b > value_a:
            return self._encode(sign_b, value_b - value_a)
        return 0

    def mul(self, left, right):
        kind_a, sign_a, value_a = self._decode(left)
        kind_b, sign_b, value_b = self._decode(right)
        if "nan" in (kind_a, kind_b):
            return self.canonical_nan
        sign = sign_a ^ sign_b
        if "inf" in (kind_a, kind_b):
            if "zero" in (kind_a, kind_b):
                return self.canonical_nan
            return (sign << (self.width - 1)) | self.inf
        if "zero" in (kind_a, kind_b):
            return sign << (self.width - 1)
        return self._encode(sign, value_a * value_b)

    def fma(self, left, right, addend):
        """FMA exacte avant l'unique arrondi final, y compris les cas spéciaux."""
        kind_a, sign_a, value_a = self._decode(left)
        kind_b, sign_b, value_b = self._decode(right)
        kind_c, sign_c, value_c = self._decode(addend)
        if "nan" in (kind_a, kind_b, kind_c):
            return self.canonical_nan
        product_sign = sign_a ^ sign_b
        if "inf" in (kind_a, kind_b):
            if "zero" in (kind_a, kind_b):
                return self.canonical_nan
            if kind_c == "inf" and sign_c != product_sign:
                return self.canonical_nan
            return (product_sign << (self.width - 1)) | self.inf
        if kind_c == "inf":
            return (sign_c << (self.width - 1)) | self.inf
        if "zero" in (kind_a, kind_b):
            if kind_c == "zero":
                sign = product_sign if product_sign == sign_c else 0
                return sign << (self.width - 1)
            return addend
        product = value_a * value_b
        if product_sign:
            product = -product
        addend_value = -value_c if sign_c else value_c
        result = product + addend_value
        if result == 0:
            return 0
        return self._encode(int(result < 0), abs(result))


def add(left, right, width=32):
    return IEEESemantics(width).add(left, right)


def mul(left, right, width=32):
    return IEEESemantics(width).mul(left, right)


def fma(left, right, addend, width=32):
    return IEEESemantics(width).fma(left, right, addend)
