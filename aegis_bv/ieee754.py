"""Noyau de référence IEEE-754 binaire32/binaire64, arithmétique exacte.

Les entrées et sorties sont des motifs binaires non signés. Les opérations
finies sont calculées avec des rationnels exacts puis arrondies une seule
fois au pair le plus proche. Ce module est une référence de test et de
futur front-end : il ne constitue pas, à lui seul, une preuve Lean 4 et ne
change aucun verdict de l'optimiseur.
"""

from fractions import Fraction
from math import isqrt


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


def _round_sqrt_ratio(numerator, denominator):
    quotient = isqrt(numerator // denominator)
    midpoint = 4 * numerator
    threshold = denominator * (2 * quotient + 1) ** 2
    if midpoint > threshold or (midpoint == threshold and quotient & 1):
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

    def sub(self, left, right):
        self._check(right)
        return self.add(left, right ^ self.sign_bit)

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

    def div(self, left, right):
        kind_a, sign_a, value_a = self._decode(left)
        kind_b, sign_b, value_b = self._decode(right)
        sign = sign_a ^ sign_b
        sign_bit = sign << (self.width - 1)
        if "nan" in (kind_a, kind_b):
            return self.canonical_nan
        if kind_a == kind_b == "inf":
            return self.canonical_nan
        if kind_a == "inf":
            return sign_bit | self.inf
        if kind_b == "inf":
            return sign_bit
        if kind_b == "zero":
            if kind_a == "zero":
                return self.canonical_nan
            return sign_bit | self.inf
        if kind_a == "zero":
            return sign_bit
        return self._encode(sign, value_a / value_b)

    def _encode_sqrt(self, sign, magnitude):
        sign_bit = sign << (self.width - 1)
        if magnitude == 0:
            return sign_bit

        def encode_normal(exponent, significand):
            if significand == 1 << (self.frac_bits + 1):
                exponent += 1
                significand = 1 << self.frac_bits
            if exponent > self.emax:
                return sign_bit | self.inf
            return (sign_bit | ((exponent + self.bias) << self.frac_bits)
                    | (significand - (1 << self.frac_bits)))

        exponent = _floor_log2(magnitude) // 2
        if exponent >= self.emin:
            radicand = magnitude * _pow2(2 * (self.frac_bits - exponent))
            significand = _round_sqrt_ratio(
                radicand.numerator, radicand.denominator)
            return encode_normal(exponent, significand)
        quantum = self.emin - self.frac_bits
        radicand = magnitude * _pow2(-2 * quantum)
        significand = _round_sqrt_ratio(
            radicand.numerator, radicand.denominator)
        if significand == 0:
            return sign_bit
        if significand <= 1 << self.frac_bits:
            return sign_bit | significand
        return encode_normal(self.emin, significand)

    def sqrt(self, value):
        kind, sign, magnitude = self._decode(value)
        if kind == "nan":
            return self.canonical_nan
        if kind == "zero":
            return value
        if kind == "inf":
            return self.canonical_nan if sign else value
        if sign:
            return self.canonical_nan
        return self._encode_sqrt(0, magnitude)

    def hypot(self, left, right):
        kind_a, _sign_a, value_a = self._decode(left)
        kind_b, _sign_b, value_b = self._decode(right)
        if "inf" in (kind_a, kind_b):
            return self.inf
        if "nan" in (kind_a, kind_b):
            return self.canonical_nan
        return self._encode_sqrt(0, value_a * value_a + value_b * value_b)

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


def sub(left, right, width=32):
    return IEEESemantics(width).sub(left, right)


def div(left, right, width=32):
    return IEEESemantics(width).div(left, right)


def sqrt(value, width=32):
    return IEEESemantics(width).sqrt(value)


def hypot(left, right, width=32):
    return IEEESemantics(width).hypot(left, right)


def fma(left, right, addend, width=32):
    return IEEESemantics(width).fma(left, right, addend)


def binary_format(width):
    """Décrit les champs d'un format binaire supporté par le modèle exact."""
    if width == 16:
        return {"width": 16, "exp_bits": 5, "frac_bits": 10, "bias": 15}
    if width == 32:
        return {"width": 32, "exp_bits": 8, "frac_bits": 23, "bias": 127}
    raise ValueError("modèle exact supporté : binary16 ou binary32")


def _binary_fields(width, bits):
    fmt = binary_format(width)
    if not isinstance(bits, int) or isinstance(bits, bool) \
            or not 0 <= bits < (1 << width):
        raise ValueError("motif binaire hors du format")
    frac = fmt["frac_bits"]
    return ((bits >> (width - 1)) & 1,
            (bits >> frac) & ((1 << fmt["exp_bits"]) - 1),
            bits & ((1 << frac) - 1))


def _normal_fields(width, bits):
    sign, exponent, mantissa = _binary_fields(width, bits)
    fmt = binary_format(width)
    if exponent == 0 or exponent == (1 << fmt["exp_bits"]) - 1:
        return None
    return sign, exponent, mantissa


def exact_add_model(width, left, right):
    """Addition normale exacte à signe et exposant identiques, ou ``None``.

    Le résultat doit tenir sans arrondi après normalisation. Les autres
    cas (opposés, exposants différents, zéros, sous-normaux, NaN, infinis
    et débordement) sont délibérément hors du modèle.
    """
    a = _normal_fields(width, left)
    b = _normal_fields(width, right)
    if a is None or b is None:
        return None
    sign_a, exp_a, mant_a = a
    sign_b, exp_b, mant_b = b
    fmt = binary_format(width)
    exp_max = (1 << fmt["exp_bits"]) - 1
    if sign_a != sign_b or exp_a != exp_b or exp_a >= exp_max - 1:
        return None
    frac = fmt["frac_bits"]
    hidden = 1 << frac
    total = (hidden + mant_a) + (hidden + mant_b)
    if total & 1:
        return None
    normalized = total >> 1
    if not hidden <= normalized < (hidden << 1):
        return None
    result_exp = exp_a + 1
    if result_exp >= exp_max:
        return None
    return ((sign_a << (width - 1)) | (result_exp << frac)
            | (normalized - hidden))


def exact_mul_model(width, left, right):
    """Multiplication normale exacte sans bits perdus, ou ``None``.

    Le produit est normalisé exactement ; les cas avec arrondi, zéro,
    sous-normal, NaN, infini ou exposant resultant invalide sont refusés.
    """
    a = _normal_fields(width, left)
    b = _normal_fields(width, right)
    if a is None or b is None:
        return None
    sign_a, exp_a, mant_a = a
    sign_b, exp_b, mant_b = b
    fmt = binary_format(width)
    frac = fmt["frac_bits"]
    hidden = 1 << frac
    product = (hidden + mant_a) * (hidden + mant_b)
    shift = frac if product < (1 << (2 * frac + 1)) else frac + 1
    if product & ((1 << shift) - 1):
        return None
    normalized = product >> shift
    if not hidden <= normalized < (hidden << 1):
        return None
    exponent_sum = exp_a + exp_b
    minimum_sum = fmt["bias"] + 1 if shift == frac else fmt["bias"]
    if exponent_sum < minimum_sum:
        return None
    result_exp = exponent_sum - fmt["bias"] - frac + shift
    if not 1 <= result_exp < (1 << fmt["exp_bits"]) - 1:
        return None
    return (((sign_a ^ sign_b) << (width - 1)) | (result_exp << frac)
            | (normalized - hidden))


def reference_binary_op(width, op, left, right):
    """Référence indépendante utilisée pour vérifier le modèle exact."""
    if width == 32:
        return getattr(IEEESemantics(32), op)(left, right)
    if width != 16 or op not in ("add", "mul"):
        raise ValueError("référence supportée : binary16 add/mul et binary32")
    import struct
    fmt = binary_format(16)
    try:
        a = struct.unpack(">e", left.to_bytes(2, "big"))[0]
        b = struct.unpack(">e", right.to_bytes(2, "big"))[0]
        value = a + b if op == "add" else a * b
        return int.from_bytes(struct.pack(">e", value), "big")
    except (OverflowError, struct.error, ValueError):
        return None
