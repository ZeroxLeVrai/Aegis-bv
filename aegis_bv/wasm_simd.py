"""Frontend fail-closed pour le sous-ensemble SIMD128 du texte Wasm."""

from __future__ import annotations

import re

try:
    from .ir import MASK128
except ImportError:
    from ir import MASK128


_OPS = {
    "i32x4.add": "vadd32",
    "i32x4.sub": "vsub32",
    "v128.xor": "vxor128",
    "i32x4.xor": "vxor128",
    "v128.and": "and",
    "i32x4.and": "and",
    "v128.or": "or",
    "i32x4.or": "or",
    "i8x16.swizzle": "vpshufb",
}
_LANES = {"i8x16": 8, "i16x8": 16, "i32x4": 32, "i64x2": 64}


def _tokens(text):
    return re.findall(r"\(|\)|[^\s()]+", text)


def _close(tokens, opening):
    depth = 0
    for index in range(opening, len(tokens)):
        if tokens[index] == "(":
            depth += 1
        elif tokens[index] == ")":
            depth -= 1
            if depth == 0:
                return index
    raise ValueError("expression Wasm non fermée")


def _integer(token):
    value = int(token, 0)
    return value & MASK128


def _constant(tokens, index):
    lane_type = tokens[index + 2]
    if lane_type not in _LANES:
        raise ValueError(f"type de lane Wasm non supporté : {lane_type}")
    bits = _LANES[lane_type]
    count = 128 // bits
    end = _close(tokens, index)
    values = tokens[index + 3:end]
    if len(values) != count:
        raise ValueError(f"{lane_type} attend {count} lanes")
    mask = (1 << bits) - 1
    result = 0
    for lane, token in enumerate(values):
        result |= (int(token, 0) & mask) << (lane * bits)
    return result & MASK128, end + 1


def _function(tokens):
    starts = [i for i, token in enumerate(tokens)
              if token == "func" and i > 0 and tokens[i - 1] == "("]
    if len(starts) != 1:
        raise ValueError("un seul module/fonction Wasm est supporté")
    start = starts[0] - 1
    end = _close(tokens, start)
    n_inputs = 0
    body_start = None
    index = start + 2
    while index < end:
        token = tokens[index]
        if token == "param":
            if tokens[index + 1] == "(":
                close = _close(tokens, index + 1)
            else:
                close = index + 1
                while close < end and tokens[close] != ")":
                    close += 1
            inner = tokens[index + 1:close]
            types = [item for item in inner if item in ("v128", "i32", "i64", "f32", "f64")]
            if not types or any(item != "v128" for item in types):
                raise ValueError("seuls les paramètres v128 sont supportés")
            n_inputs += len(types)
            index = close + 1
            continue
        if token == "result":
            if index + 2 >= end or tokens[index + 1] != "v128":
                raise ValueError("le résultat Wasm doit être v128")
            body_start = index + 3
            index = body_start
            continue
        index += 1
    if body_start is None or body_start >= end or tokens[body_start] != "(":
        raise ValueError("une expression folded v128 est attendue")
    if n_inputs < 1 or n_inputs > 2:
        raise ValueError("le frontend SIMD supporte un ou deux paramètres v128")
    return body_start, end, n_inputs


def _tree(tokens, index, n_inputs):
    if tokens[index] != "(":
        raise ValueError("expression Wasm mal formée")
    head = tokens[index + 1]
    if head == "local.get":
        try:
            lane = int(tokens[index + 2], 0)
        except (ValueError, IndexError):
            raise ValueError("local.get SIMD doit utiliser un index numérique")
        if (lane < 0 or lane >= n_inputs or index + 3 >= len(tokens)
                or tokens[index + 3] != ")"):
            raise ValueError("local.get SIMD hors paramètres ou mal formé")
        return ("var", lane), index + 4
    if head == "v128.const":
        value, after = _constant(tokens, index)
        return ("const", value), after
    if head not in _OPS:
        raise ValueError(f"instruction Wasm SIMD non supportée : {head}")
    cursor = index + 2
    args = []
    while cursor < len(tokens) and tokens[cursor] != ")":
        if tokens[cursor] != "(":
            raise ValueError("opérande Wasm folded attendu")
        child, cursor = _tree(tokens, cursor, n_inputs)
        args.append(child)
    if len(args) != 2 or cursor >= len(tokens):
        raise ValueError(f"{head} attend deux opérandes")
    return ("op", _OPS[head], args), cursor + 1


def _linearize(tree, n_inputs):
    consts = [0, 1]

    def collect(node):
        if node[0] == "const":
            value = node[1] & MASK128
            if value not in consts:
                consts.append(value)
        elif node[0] == "op":
            for child in node[2]:
                collect(child)

    collect(tree)
    prog = []

    def emit(node):
        if node[0] == "var":
            return node[1]
        if node[0] == "const":
            return n_inputs + consts.index(node[1] & MASK128)
        op = node[1]
        left, right = (emit(child) for child in node[2])
        prog.append((op, left, right, 0, 0))
        return n_inputs + len(consts) + len(prog) - 1

    result = emit(tree)
    if result != n_inputs + len(consts) + len(prog) - 1:
        raise ValueError("programmation SIMD invalide")
    return prog, consts, n_inputs


def parse_wasm_simd(text):
    tokens = _tokens(text)
    body_start, end, n_inputs = _function(tokens)
    tree, after = _tree(tokens, body_start, n_inputs)
    if after != end:
        raise ValueError("tokens Wasm supplémentaires après l’expression")
    if tree[0] != "op":
        raise ValueError("le corps SIMD doit contenir une opération")
    return _linearize(tree, n_inputs)
