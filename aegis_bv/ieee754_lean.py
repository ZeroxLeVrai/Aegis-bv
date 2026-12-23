"""Front-end IEEE-754 bit-précis et certificats Lean 4 fail-closed.

Le sous-ensemble arithmétique est volontairement partiel : additions
normales binary16/binary32 à signe et exposant identiques sans arrondi, et
multiplications normales binary16/binary32 dont le produit est exactement
représentable. Les autres opérations ne sont pas réécrites. Les intrinsèques
``fabs``, ``fneg`` et ``copysign`` sont abaissés pour binary16/32/64 avec des
théorèmes génériques sur les champs ``sign/exp/mant``.
"""

from __future__ import annotations

import hashlib
import os
import re
import tempfile
from fractions import Fraction

try:
    from .ieee754 import (exact_add_model, exact_mul_model,
                          reference_binary_op)
except ImportError:
    from ieee754 import exact_add_model, exact_mul_model, reference_binary_op


_FORMATS = {
    16: ("half", "f16", 5, 10, 15),
    32: ("float", "f32", 8, 23, 127),
    64: ("double", "f64", 11, 52, 1023),
}
_PREFIX = "aegis_ieee_"
_INTRINSIC_RE = re.compile(
    r"^(?P<indent>\s*)%(?P<dst>[\w.$]+)\s*=\s*call\s+"
    r"(?P<ty>half|float|double)\s+@llvm\."
    r"(?P<op>fabs|fneg|copysign)\.(?P<suffix>f16|f32|f64)\s*"
    r"\((?P<args>.*)\)\s*$")
_ARG_RE = re.compile(r"^(half|float|double)\s+(%[\w.$]+)$")
_FNEG_RE = re.compile(
    r"^(?P<indent>\s*)%(?P<dst>[\w.$]+)\s*=\s*fneg\s+"
    r"(?P<ty>half|float|double)\s+(?P<operand>%[\w.$]+)\s*$")


def _ll_ast():
    try:
        from . import ll_ast
    except ImportError:
        import ll_ast
    return ll_ast


def _lean_judge():
    try:
        from . import lean_judge
    except ImportError:
        import lean_judge
    return lean_judge


def _signed(value, width):
    return value if value < (1 << (width - 1)) else value - (1 << width)


def _pow2(exponent):
    if exponent >= 0:
        return Fraction(1 << exponent, 1)
    return Fraction(1, 1 << -exponent)


def _floor_log2(value):
    exponent = value.numerator.bit_length() - value.denominator.bit_length()
    if exponent >= 0:
        if value.numerator < (value.denominator << exponent):
            exponent -= 1
    elif (value.numerator << -exponent) < value.denominator:
        exponent -= 1
    return exponent


def _exact_decimal_bits(text, width):
    if len(text) > 256 or re.fullmatch(
            r"[+-]?(?:\d+(?:\.\d*)?|\.\d+)(?:[eE][+-]?\d+)?",
            text) is None:
        return None
    try:
        value = Fraction(text)
    except (ValueError, OverflowError, ZeroDivisionError):
        return None
    sign = int(value < 0)
    if value < 0:
        value = -value
    _ty, _suffix, exp_bits, frac_bits, bias = _FORMATS[width]
    sign_bit = sign << (width - 1)
    if value == 0:
        return sign_bit
    exp_max = (1 << exp_bits) - 1
    emin = 1 - bias
    emax = bias
    exponent = _floor_log2(value)
    if exponent > emax:
        return None
    if exponent >= emin:
        scaled = value / _pow2(exponent - frac_bits)
        if scaled.denominator != 1:
            return None
        significand = scaled.numerator
        if not (1 << frac_bits) <= significand < (1 << (frac_bits + 1)):
            return None
        exponent_field = exponent + bias
        if not 1 <= exponent_field < exp_max:
            return None
        return (sign_bit | (exponent_field << frac_bits)
                | (significand - (1 << frac_bits)))
    scaled = value / _pow2(emin - frac_bits)
    if scaled.denominator != 1:
        return None
    fraction = scaled.numerator
    if not 0 < fraction < (1 << frac_bits):
        return None
    return sign_bit | fraction


def _lean_lit(value, width):
    return f"(0x{value:x} : BitVec {width})"


def _field_defs(width):
    _ty, _suffix, exp_bits, frac_bits, _bias = _FORMATS[width]
    p = _PREFIX
    return f"""def {p}sign{width} (x : BitVec {width}) : BitVec 1 :=
  BitVec.extractLsb' {width - 1} 1 x
def {p}exp{width} (x : BitVec {width}) : BitVec {exp_bits} :=
  BitVec.extractLsb' {frac_bits} {exp_bits} x
def {p}mant{width} (x : BitVec {width}) : BitVec {frac_bits} :=
  BitVec.extractLsb' 0 {frac_bits} x
def {p}pack{width} (s : BitVec 1) (e : BitVec {exp_bits})
    (m : BitVec {frac_bits}) : BitVec {width} :=
  (BitVec.zeroExtend {width} s <<< {width - 1}) |||
  (BitVec.zeroExtend {width} e <<< {frac_bits}) |||
  BitVec.zeroExtend {width} m
"""


def _bitwise_defs(width):
    p = _PREFIX
    sign_bit = 1 << (width - 1)
    magnitude_mask = sign_bit - 1
    return f"""def {p}fabs_ref{width} (x : BitVec {width}) : BitVec {width} :=
  {p}pack{width} 0 ({p}exp{width} x) ({p}mant{width} x)
def {p}fabs_low{width} (x : BitVec {width}) : BitVec {width} :=
  x &&& 0x{magnitude_mask:x}
def {p}fneg_ref{width} (x : BitVec {width}) : BitVec {width} :=
  {p}pack{width} ({p}sign{width} x ^^^ 1) ({p}exp{width} x) ({p}mant{width} x)
def {p}fneg_low{width} (x : BitVec {width}) : BitVec {width} :=
  x ^^^ 0x{sign_bit:x}
def {p}copysign_ref{width} (x y : BitVec {width}) : BitVec {width} :=
  {p}pack{width} ({p}sign{width} y) ({p}exp{width} x) ({p}mant{width} x)
def {p}copysign_low{width} (x y : BitVec {width}) : BitVec {width} :=
  (x &&& 0x{magnitude_mask:x}) ||| (y &&& 0x{sign_bit:x})
"""


def _bitwise_theorems(width):
    p = _PREFIX
    names = []
    chunks = []
    for op, arity in (("fabs", 1), ("fneg", 1), ("copysign", 2)):
        name = f"{p}{op}{width}_ok"
        names.append(name)
        if arity == 1:
            sig = f"(x : BitVec {width})"
            args = "x"
        else:
            sig = f"(x y : BitVec {width})"
            args = "x y"
        simp = (f"{p}{op}_low{width}, {p}{op}_ref{width}, "
                f"{p}pack{width}, {p}sign{width}, {p}exp{width}, "
                f"{p}mant{width}")
        chunks.append(
            f"theorem {name} {sig} : {p}{op}_low{width} {args} = "
            f"{p}{op}_ref{width} {args} := by\n"
            f"  simp [{simp}] <;> bv_decide\n"
            f"#print axioms {name}\n")
    return names, "\n".join(chunks)


def _sig_def(width):
    p = _PREFIX
    _ty, _suffix, _exp_bits, frac_bits, _bias = _FORMATS[width]
    sig_bits = frac_bits + 1
    return f"""def {p}sig{width} (x : BitVec {width}) : BitVec {sig_bits} :=
  (0x{hidden_hex(frac_bits)} : BitVec {sig_bits}) +
  BitVec.zeroExtend {sig_bits} ({p}mant{width} x)
"""


def hidden_hex(frac_bits):
    return f"{1 << frac_bits:x}"


def _add_exact_def(width):
    p = _PREFIX
    _ty, _suffix, exp_bits, frac_bits, _bias = _FORMATS[width]
    exp_max = (1 << exp_bits) - 1
    sum_bits = frac_bits + 2
    return f"""def {p}add_exact{width} (a b : BitVec {width}) : BitVec {width} :=
  if ({p}sign{width} a == {p}sign{width} b &&
      {p}exp{width} a == {p}exp{width} b &&
      !({p}exp{width} a == 0) && !({p}exp{width} a == 0x{exp_max:x}) &&
      !({p}exp{width} a == 0x{exp_max - 1:x})) then
    let sum : BitVec {sum_bits} :=
      BitVec.zeroExtend {sum_bits} ({p}sig{width} a) +
      BitVec.zeroExtend {sum_bits} ({p}sig{width} b)
    if (sum &&& 1) == 0 then
      {p}pack{width} ({p}sign{width} a) ({p}exp{width} a + 1)
        (BitVec.extractLsb' 0 {frac_bits} (sum >>> 1))
    else
      0
  else
    0
"""


def _mul_exact_def(width):
    p = _PREFIX
    _ty, _suffix, exp_bits, frac_bits, bias = _FORMATS[width]
    exp_max = (1 << exp_bits) - 1
    sig_bits = frac_bits + 1
    product_bits = 2 * sig_bits
    es_bits = 10 if width == 32 else 6
    low_mask = (1 << frac_bits) - 1
    high_mask = (1 << (frac_bits + 1)) - 1
    return f"""def {p}mul_exact{width} (a b : BitVec {width}) : BitVec {width} :=
  if ({p}exp{width} a == 0 || {p}exp{width} a == 0x{exp_max:x} ||
      {p}exp{width} b == 0 || {p}exp{width} b == 0x{exp_max:x}) then
    0
  else
    let p : BitVec {product_bits} :=
      BitVec.zeroExtend {product_bits} ({p}sig{width} a) *
      BitVec.zeroExtend {product_bits} ({p}sig{width} b)
    let es : BitVec {es_bits} :=
      BitVec.zeroExtend {es_bits} ({p}exp{width} a) +
      BitVec.zeroExtend {es_bits} ({p}exp{width} b)
    if (p >>> {product_bits - 1}) == 0 then
      if (p &&& 0x{low_mask:x}) == 0 then
        if es < {bias + 1} then 0 else
        if es > {bias + exp_max - 1} then 0 else
          {p}pack{width} ({p}sign{width} a ^^^ {p}sign{width} b)
            (BitVec.extractLsb' 0 {exp_bits} (es - {bias}))
            (BitVec.extractLsb' 0 {frac_bits} (p >>> {frac_bits}))
      else
        0
    else
      if (p &&& 0x{high_mask:x}) == 0 then
        if es < {bias} then 0 else
        if es > {bias + exp_max - 2} then 0 else
          {p}pack{width} ({p}sign{width} a ^^^ {p}sign{width} b)
            (BitVec.extractLsb' 0 {exp_bits} (es - {bias - 1}))
            (BitVec.extractLsb' 0 {frac_bits} (p >>> {frac_bits + 1}))
      else
        0
"""


def _arith_defs(width):
    return (_sig_def(width) + _add_exact_def(width) + _mul_exact_def(width))


def _proof_name(kind, width, line, dst):
    digest = hashlib.sha256(f"{kind}:{width}:{line}:{dst}".encode()).hexdigest()[:12]
    return f"{_PREFIX}{kind}{width}_{digest}"


def _parse_float_bits(text, ty):
    value = re.sub(r"^([+-]?)0\s+([xX].*)$", r"\g<1>0\2", text.strip())
    width = {"half": 16, "float": 32, "double": 64}.get(ty)
    if width is None:
        return None
    try:
        if ty == "half":
            match = re.fullmatch(r"0[xX][hH]([0-9a-fA-F]{4})", value)
            if match:
                return int(match.group(1), 16)
        if re.fullmatch(r"[+-]?0[xX][0-9a-fA-F]+", value):
            digits = value.split("x", 1)[1] if "x" in value else value.split("X", 1)[1]
            if len(digits) != width // 4:
                return None
            return int(value, 16) & ((1 << width) - 1)
        return _exact_decimal_bits(value, width)
    except (ValueError, OverflowError):
        return None


def _raw_line(text, line):
    lines = text.splitlines()
    return lines[line - 1] if line is not None and 0 < line <= len(lines) else ""


def _fresh_name(dst, counter, used):
    while True:
        name = f"{dst}.ieee{counter}"
        counter += 1
        if name not in used:
            used.add(name)
            return name, counter


def _intrinsic_candidates(text, used):
    out = []
    counter = 0
    for number, raw in enumerate(text.splitlines(), 1):
        if ";" in raw or "!" in raw:
            continue
        match = _INTRINSIC_RE.match(raw)
        if match is None:
            fneg = _FNEG_RE.match(raw)
            if fneg is None:
                continue
            ty = fneg.group("ty")
            width = {"half": 16, "float": 32, "double": 64}[ty]
            synthetic = (f"{fneg.group('indent')}%{fneg.group('dst')} = call "
                         f"{ty} @llvm.fneg.{_FORMATS[width][1]}({ty} "
                         f"{fneg.group('operand')})")
            match = _INTRINSIC_RE.match(synthetic)
        if match is None:
            continue
        ty = match.group("ty")
        width = {"half": 16, "float": 32, "double": 64}[ty]
        if match.group("suffix") != _FORMATS[width][1]:
            continue
        op = match.group("op")
        expected_args = 2 if op == "copysign" else 1
        try:
            args = _ll_ast()._split_top(match.group("args"))
        except Exception:
            continue
        if len(args) != expected_args:
            continue
        operands = []
        valid = True
        for arg in args:
            arg_match = _ARG_RE.match(arg.strip())
            if arg_match is None or arg_match.group(1) != ty:
                valid = False
                break
            operands.append(arg_match.group(2))
        if not valid:
            continue
        dst = match.group("dst")
        indent = match.group("indent")
        bit_width = width
        sign_bit = 1 << (bit_width - 1)
        magnitude_mask = sign_bit - 1
        replacements = []
        temp_names = []
        for index, operand in enumerate(operands):
            temp, counter = _fresh_name(dst, counter, used)
            temp_names.append(temp)
            replacements.append(
                f"{indent}%{temp} = bitcast {ty} {operand} to i{bit_width}")
        if op == "fabs":
            temp, counter = _fresh_name(dst, counter, used)
            replacements.append(
                f"{indent}%{temp} = and i{bit_width} %{temp_names[0]}, "
                f"{_signed(magnitude_mask, bit_width)}")
            result = temp
        elif op == "fneg":
            temp, counter = _fresh_name(dst, counter, used)
            replacements.append(
                f"{indent}%{temp} = xor i{bit_width} %{temp_names[0]}, "
                f"{_signed(sign_bit, bit_width)}")
            result = temp
        else:
            left_temp, counter = _fresh_name(dst, counter, used)
            right_temp, counter = _fresh_name(dst, counter, used)
            result_temp, counter = _fresh_name(dst, counter, used)
            replacements.append(
                f"{indent}%{left_temp} = and i{bit_width} "
                f"%{temp_names[0]}, {_signed(magnitude_mask, bit_width)}")
            replacements.append(
                f"{indent}%{right_temp} = and i{bit_width} "
                f"%{temp_names[1]}, {_signed(sign_bit, bit_width)}")
            replacements.append(
                f"{indent}%{result_temp} = or i{bit_width} "
                f"%{left_temp}, %{right_temp}")
            result = result_temp
        replacements.append(
            f"{indent}%{dst} = bitcast i{bit_width} %{result} to {ty}")
        out.append({
            "line": number, "kind": op, "width": width,
            "proof": f"{_PREFIX}{op}{width}_ok",
            "replacement": "\n".join(replacements),
        })
    return out


def _arithmetic_candidates(text):
    try:
        module = _ll_ast().parse_module(text)
    except Exception:
        return []
    out = []
    for func in module.functions:
        for block in func.blocks:
            for inst in block.insts:
                if inst.op not in ("fadd", "fmul") or inst.flags \
                        or not inst.dst or inst.line_first != inst.line_last:
                    continue
                if inst.type.kind not in ("half", "float") or len(inst.ops) != 2:
                    continue
                raw = _raw_line(text, inst.line_first)
                if ";" in raw or "!" in raw:
                    continue
                width = 16 if inst.type.kind == "half" else 32
                left = _parse_float_bits(inst.ops[0], inst.type.kind)
                right = _parse_float_bits(inst.ops[1], inst.type.kind)
                if left is None or right is None:
                    continue
                model = exact_add_model if inst.op == "fadd" else exact_mul_model
                result = model(width, left, right)
                if result is None:
                    continue
                reference = reference_binary_op(width, inst.op[1:], left, right)
                if reference != result:
                    continue
                replacement = (f"  %{inst.dst} = bitcast i{width} "
                               f"{_signed(result, width)} to {inst.type.kind}")
                out.append({
                    "line": inst.line_first, "kind": inst.op, "width": width,
                    "left": left, "right": right, "result": result,
                    "proof": _proof_name(inst.op, width, inst.line_first, inst.dst),
                    "replacement": replacement,
                })
    return out


def collect_candidates(text):
    """Collecte uniquement les réécritures supportées et differentialement vérifiées."""
    used = set(re.findall(r"%([\w.$]+)", text))
    candidates = _intrinsic_candidates(text, used)
    candidates.extend(_arithmetic_candidates(text))
    by_line = {}
    for candidate in candidates:
        if candidate["line"] not in by_line:
            by_line[candidate["line"]] = candidate
    return [by_line[line] for line in sorted(by_line)]


def build_lean_certificate(candidates):
    """Construit une suite Lean et la liste des théorèmes à auditer individuellement."""
    lean_judge = _lean_judge()
    LEAN_HEADER = lean_judge.LEAN_HEADER
    _validate_name = lean_judge._validate_name
    widths = sorted({c["width"] for c in candidates})
    chunks = [LEAN_HEADER]
    names = []
    for width in widths:
        chunks.append(_field_defs(width))
        if any(c["kind"] in ("fabs", "fneg", "copysign") and c["width"] == width
               for c in candidates):
            chunks.append(_bitwise_defs(width))
            theorem_names, theorem_code = _bitwise_theorems(width)
            names.extend(theorem_names)
            chunks.append(theorem_code)
        if any(c["kind"] in ("fadd", "fmul") and c["width"] == width
               for c in candidates):
            chunks.append(_arith_defs(width))
    for candidate in candidates:
        if candidate["kind"] not in ("fadd", "fmul"):
            continue
        width = candidate["width"]
        name = candidate["proof"]
        _validate_name(name)
        names.append(name)
        model = "add_exact" if candidate["kind"] == "fadd" else "mul_exact"
        p = _PREFIX
        chunks.append(
            f"theorem {name} : {p}{model}{width} "
            f"{_lean_lit(candidate['left'], width)} "
            f"{_lean_lit(candidate['right'], width)} = "
            f"{_lean_lit(candidate['result'], width)} := by\n"
            f"  simp [{p}{model}{width}, {p}sig{width}, {p}pack{width}, "
            f"{p}sign{width}, {p}exp{width}, {p}mant{width}] <;> bv_decide\n"
            f"#print axioms {name}\n")
    if len(names) != len(set(names)):
        raise ValueError("théorèmes IEEE dupliqués")
    return "\n".join(chunks), names


def _run_certification(code, names, certifier=None):
    if certifier is not False:
        if certifier is not None:
            return certifier(code, names)
        lean_judge = _lean_judge()
        fd, path = tempfile.mkstemp(prefix="aegis_ieee_", suffix=".lean")
        os.close(fd)
        try:
            return lean_judge._run_batch_lean(
                code, path, 300, names,
                env={**os.environ, **lean_judge._repo_lean_env()})
        finally:
            if os.path.exists(path):
                os.remove(path)
    return {name: ("SKIPPED", "certification désactivée", 0.0) for name in names}


def _apply_candidates(text, candidates):
    lines = text.splitlines(keepends=True)
    for candidate in sorted(candidates, key=lambda c: c["line"], reverse=True):
        index = candidate["line"] - 1
        if index < 0 or index >= len(lines):
            return text
        old = lines[index]
        ending = "\r\n" if old.endswith("\r\n") else "\n" if old.endswith("\n") else ""
        lines[index] = candidate["replacement"] + ending
    return "".join(lines)


def ieee754_pass(text, certifier=None, verbose=False):
    """Abaisse les seuls cas IEEE prouvés ; retourne ``(texte, rapport)``.

    ``certifier`` est injectable pour les tests. En production, chaque nom de
    théorème doit obtenir ``OK`` avec son audit `#print axioms`; sinon le texte
    original est retourne sans aucune réécriture.
    """
    report = {"status": "SKIPPED", "candidates": 0, "rewritten": 0,
              "proofs": {}}
    try:
        candidates = collect_candidates(text)
    except Exception as exc:
        report["status"] = "PARSE_ERROR"
        report["error"] = type(exc).__name__
        return text, report
    report["candidates"] = len(candidates)
    if not candidates:
        return text, report
    try:
        code, names = build_lean_certificate(candidates)
        results = _run_certification(code, names, certifier=certifier)
    except Exception as exc:
        report["status"] = "ERROR"
        report["error"] = type(exc).__name__
        return text, report
    report["proofs"] = {name: value[0] for name, value in results.items()}
    bad = [name for name in names if results.get(name, ("FAIL",))[0] != "OK"]
    if bad:
        report["status"] = results.get(bad[0], ("FAIL",))[0]
        if verbose:
            print(f"  ▶ IEEE-754 : certificat non prouvé ({report['status']})")
        return text, report
    new_text = _apply_candidates(text, candidates)
    if new_text == text:
        return text, report
    try:
        _ll_ast().parse_module(new_text)
    except Exception:
        report["status"] = "VERIFY_FAIL"
        return text, report
    report["status"] = "OK"
    report["rewritten"] = len(candidates)
    return new_text, report


__all__ = ["collect_candidates", "build_lean_certificate", "ieee754_pass"]
