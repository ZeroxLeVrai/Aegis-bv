"""Passes amont 0.6.4 — mémoire noalias et polynômes modulaires.

Ces fonctions sont des générateurs, jamais des juges. Les transformations
mémoire conservent les loads dans le LLVM source et les candidats polynomiaux
sont revérifiés contre la spécification originale par le pipeline.
"""

import random
import re

from ir import (prog_cost, prog_on_tests, prog_on_tests_generic,
                validate_regs)
from ll_ast import parse_module

_ARITH = frozenset(("add", "sub", "mul"))
_WRITE_OPS = frozenset(("store", "call", "atomicrmw", "cmpxchg", "fence",
                        "va_arg", "invoke", "landingpad"))
_PTR_RE = re.compile(r"^ptr\s+%([\w.]+)(?:\s*,.*)?$")
_CONST_RE = re.compile(r"^i\d+\s+(-?(?:0x[0-9a-fA-F]+|\d+))$")
_LOAD_PTR_RE = re.compile(r"^ptr\s+%([\w.]+)(?:\s*,.*)?$")
_MAX_TERMS = 32
_MAX_DEGREE = 16
_MAX_EXPR_NODES = 160
_MAX_RUNS = 32
_MAX_VARIABLES = 8


def _ptr_name(operand):
    match = _PTR_RE.match(operand.strip())
    return match.group(1) if match else None


def _constant_operand(operand):
    match = _CONST_RE.match(operand.strip())
    if not match:
        return None
    try:
        return int(match.group(1), 0)
    except ValueError:
        return None


def _constant_gep(inst):
    if len(inst.ops) < 2:
        return None
    base = _ptr_name(inst.ops[0])
    if base is None:
        return None
    for operand in inst.ops[1:]:
        if _constant_operand(operand) is None:
            return None
    return base


def _has_write(func):
    for block in func.blocks:
        for inst in block.insts:
            if inst.op in _WRITE_OPS:
                return True
            if inst.op == "other" and re.search(
                    r"\b(?:store|call|atomicrmw|cmpxchg|fence|invoke)\b",
                    inst.text):
                return True
    return False


def noalias_readonly_load_types(text):
    """Retourne `{fonction: {résultat_load: type_entier}}` fail-closed.

    Un load est admissible si son pointeur descend d'un paramètre `noalias`,
    si la fonction ne contient aucune écriture/appel et si tous les indices
    des GEP sont constants. Le type est uniquement scalaire i8/i16/i32/i64.
    """
    try:
        if "noalias" not in text or "load" not in text:
            return {}
        module = parse_module(text)
    except Exception:
        return {}
    result = {}
    for func in module.functions:
        if _has_write(func):
            continue
        safe_params = {name for name, ty in func.params
                       if name in func.noalias_params and ty.kind == "ptr"}
        if not safe_params:
            continue
        geps = {}
        for block in func.blocks:
            for inst in block.insts:
                if inst.op == "getelementptr" and inst.dst:
                    geps[inst.dst] = _constant_gep(inst)

        def safe_ptr(name, seen=None):
            if name in safe_params:
                return True
            if name in seen:
                return False
            base = geps.get(name)
            if base is None:
                return False
            return safe_ptr(base, (seen or set()) | {name})

        lifted = {}
        for block in func.blocks:
            for inst in block.insts:
                if inst.op != "load" or not inst.dst or not inst.ops:
                    continue
                if inst.type.kind != "int" or inst.type.size not in (8, 16, 32, 64):
                    continue
                if re.search(r"\b(?:volatile|atomic)\b", inst.text):
                    continue
                pointer = _LOAD_PTR_RE.match(inst.ops[0].strip())
                if pointer and safe_ptr(pointer.group(1), set()):
                    lifted[inst.dst] = repr(inst.type)
        if lifted:
            result[func.name] = lifted
    return result


def lift_noalias_readonly_loads(text):
    """Alias public de la levée mémoire utilisée par le scanner amont."""
    return noalias_readonly_load_types(text)


def _poly_add(left, right, mask, sign=1):
    out = dict(left)
    for monomial, coefficient in right.items():
        value = (out.get(monomial, 0) + sign * coefficient) & mask
        if value:
            out[monomial] = value
        else:
            out.pop(monomial, None)
    return out


def _poly_mul(left, right, mask):
    out = {}
    for left_mono, left_coeff in left.items():
        for right_mono, right_coeff in right.items():
            monomial = tuple(sorted(left_mono + right_mono))
            if len(monomial) > _MAX_DEGREE:
                raise ValueError("degré polynomial trop élevé")
            value = (out.get(monomial, 0)
                     + left_coeff * right_coeff) & mask
            if value:
                out[monomial] = value
            else:
                out.pop(monomial, None)
            if len(out) > _MAX_TERMS:
                raise ValueError("polynôme trop dense")
    return out


def _run_polynomial(prog, consts, n_inputs, start, end, width):
    mask = (1 << width) - 1
    n_base = n_inputs + len(consts)
    polynomials = {}

    def value_poly(register):
        if register in polynomials:
            return polynomials[register]
        if not isinstance(register, int):
            raise ValueError("registre non entier")
        if 0 <= register < n_inputs:
            return {(register,): 1}
        if n_inputs <= register < n_base:
            return {(): consts[register - n_inputs] & mask}
        if n_base <= register < n_base + start:
            return {(register,): 1}
        raise ValueError("référence forward ou registre inconnu")

    for index in range(start, end):
        inst = prog[index]
        op = inst[0]
        if op not in _ARITH:
            raise ValueError("opération non polynomiale")
        left = value_poly(inst[1])
        right = value_poly(inst[2])
        if op == "add":
            value = _poly_add(left, right, mask)
        elif op == "sub":
            value = _poly_add(left, right, mask, sign=-1)
        else:
            value = _poly_mul(left, right, mask)
        polynomials[n_base + index] = value
    return polynomials[n_base + end - 1]


def _const(value):
    return ("const", value)


def _var(register):
    return ("var", register)


def _is_const(expr, value=None):
    return expr[0] == "const" and (value is None or expr[1] == value)


def _expr_add(left, right, mask):
    if _is_const(left, 0):
        return right
    if _is_const(right, 0):
        return left
    if left[0] == "const" and right[0] == "const":
        return _const((left[1] + right[1]) & mask)
    return ("add", left, right)


def _expr_mul(left, right, mask):
    if _is_const(left, 0) or _is_const(right, 0):
        return _const(0)
    if _is_const(left, 1):
        return right
    if _is_const(right, 1):
        return left
    if left[0] == "const" and right[0] == "const":
        return _const((left[1] * right[1]) & mask)
    return ("mul", left, right)


def _horner(poly, variables, mask, memo=None):
    if memo is None:
        memo = {}
    if not poly:
        return _const(0)
    key = (variables, tuple(sorted(poly.items())))
    if key in memo:
        return memo[key]
    if not variables:
        expr = _const(poly.get((), 0) & mask)
        memo[key] = expr
        return expr
    variable = variables[0]
    max_degree = max(monomial.count(variable) for monomial in poly)
    groups = [{} for _ in range(max_degree + 1)]
    for monomial, coefficient in poly.items():
        degree = monomial.count(variable)
        reduced = tuple(item for item in monomial if item != variable)
        groups[degree][reduced] = (
            groups[degree].get(reduced, 0) + coefficient) & mask
        if not groups[degree][reduced]:
            del groups[degree][reduced]
    expr = _horner(groups[max_degree], variables[1:], mask, memo)
    for degree in range(max_degree - 1, -1, -1):
        expr = _expr_mul(expr, _var(variable), mask)
        expr = _expr_add(expr, _horner(groups[degree], variables[1:], mask, memo),
                         mask)
    memo[key] = expr
    return expr


def _expr_constants(expr, out):
    if expr[0] == "const":
        if expr[1] not in out:
            out.append(expr[1])
    elif expr[0] in ("add", "mul"):
        _expr_constants(expr[1], out)
        _expr_constants(expr[2], out)


def _expr_size(expr, memo=None):
    if memo is None:
        memo = {}
    if expr in memo:
        return memo[expr]
    if expr[0] in ("const", "var"):
        size = 1
    else:
        size = 1 + _expr_size(expr[1], memo) + _expr_size(expr[2], memo)
    memo[expr] = size
    return size


def _operands(inst):
    return inst[1], inst[2], inst[3]


def _eligible_runs(prog, n_inputs, consts):
    n_base = n_inputs + len(consts)
    uses = [[] for _ in prog]
    for index, inst in enumerate(prog):
        for register in _operands(inst):
            if n_base <= register < n_base + len(prog):
                uses[register - n_base].append(index)
    runs = []
    index = 0
    while index < len(prog):
        if prog[index][0] not in _ARITH:
            index += 1
            continue
        end = index + 1
        while end < len(prog) and prog[end][0] in _ARITH:
            end += 1
        eligible = True
        for temp in range(index, end):
            outside = [use for use in uses[temp]
                       if use < index or use >= end]
            if temp != end - 1 and outside:
                eligible = False
                break
            if temp == end - 1 and not uses[temp] and end != len(prog):
                eligible = False
                break
        if eligible:
            runs.append((index, end))
        index = end
    return runs


def _differential_ok(original, original_consts, reduced, reduced_consts,
                     n_inputs, width):
    mask = (1 << width) - 1
    rng = random.Random(0x064)
    tests = [tuple(0 for _ in range(n_inputs)),
             tuple(mask for _ in range(n_inputs))]
    tests += [tuple(rng.getrandbits(width) for _ in range(n_inputs))
              for _ in range(16)]
    try:
        expected = prog_on_tests_generic(
            original, original_consts, n_inputs, tests, width)
        actual = prog_on_tests(reduced, reduced_consts, n_inputs, tests, width)
    except Exception:
        return False
    return expected == actual


def reduce_polynomial_program(prog, consts, n_inputs, width=64):
    """Réduit les runs arithmétiques modulo `2^width` avec Horner.

    Retourne `(nouveau_prog, nouvelles_consts, rapport)` uniquement si le
    coût diminue strictement et si le différentiel local passe. Retourne
    `None` sinon ; aucune approximation n'est émise.
    """
    if not prog or n_inputs < 1 or width not in (8, 16, 32, 64, 128):
        return None
    original_n_base = n_inputs + len(consts)
    try:
        runs = _eligible_runs(prog, n_inputs, consts)
        if len(runs) > _MAX_RUNS:
            return None
        expressions = {}
        extra_constants = []
        for start, end in runs:
            poly = _run_polynomial(prog, consts, n_inputs, start, end, width)
            variables = tuple(sorted({register for monomial in poly
                                      for register in monomial}))
            if len(variables) > _MAX_VARIABLES:
                continue
            expr = _horner(poly, variables, (1 << width) - 1)
            if _expr_size(expr) > _MAX_EXPR_NODES:
                continue
            expressions[(start, end)] = expr
            _expr_constants(expr, extra_constants)
        if not expressions:
            return None
        new_consts = list(consts)
        for value in extra_constants:
            if value not in new_consts:
                new_consts.append(value)
        const_indices = {value: index for index, value in enumerate(new_consts)}
        new_n_base = n_inputs + len(new_consts)
        new_prog = []
        reg_map = {}
        emitted = {}

        def const_reg(value):
            value &= (1 << width) - 1
            if value not in const_indices:
                raise ValueError("constante non préallocée")
            return n_inputs + const_indices[value]

        def resolve(register):
            if register < original_n_base:
                return register
            if register not in reg_map:
                raise ValueError("registre externe non résolu")
            return reg_map[register]

        def emit(expr):
            if expr[0] == "const":
                return const_reg(expr[1])
            if expr[0] == "var":
                return resolve(expr[1])
            if expr in emitted:
                return emitted[expr]
            left = emit(expr[1])
            right = emit(expr[2])
            register = new_n_base + len(new_prog)
            new_prog.append((expr[0], left, right, 0, 0))
            emitted[expr] = register
            return register

        selected = set(expressions)
        index = 0
        while index < len(prog):
            run = next((item for item in selected if item[0] == index), None)
            if run is not None:
                start, end = run
                reg_map[original_n_base + end - 1] = emit(expressions[run])
                index = end
                continue
            inst = prog[index]
            op, r1, r2, r3, imm = inst
            register = new_n_base + len(new_prog)
            new_prog.append((op, resolve(r1), resolve(r2), resolve(r3), imm))
            reg_map[original_n_base + index] = register
            index += 1
        if not new_prog:
            return None
        last_original = original_n_base + len(prog) - 1
        last_new = new_n_base + len(new_prog) - 1
        if reg_map.get(last_original) != last_new:
            return None
        validate_regs(new_prog, new_consts, n_inputs)
        if prog_cost(new_prog) >= prog_cost(prog):
            return None
        if not _differential_ok(prog, consts, new_prog, new_consts,
                                n_inputs, width):
            return None
        return new_prog, new_consts, {
            "runs": len(selected),
            "original_cost": prog_cost(prog),
            "reduced_cost": prog_cost(new_prog),
        }
    except Exception:
        return None
