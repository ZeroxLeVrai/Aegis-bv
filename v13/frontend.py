"""V13 — Frontends universels : expressions C-like, WebAssembly Text, LLVM IR.

- `parse_expr("(x ^ (x & (x - 1)))", arity=1)` → (spec IR, consts)
- `parse_wat(text)` : blocs arithmétiques purs i64 d'un fichier .wat
  (i64.add/sub/mul/xor/and/or/shl/shr_s/shr_u/rotl, local.get, i64.const)
- `parse_ll(text)` : instructions entières 64 bits d'un fichier .ll
  (%r = add/sub/mul/xor/and/or/shl/lshr/ashr i64 %a, %b)

Les constantes rencontrées alimentent le pool de constantes passé au moteur.
Références : bytecodealliance/wasmtime (sémantique WASM i64), AliveToolkit/
alive2 (sémantique LLVM, wrapping + shifts poison).
"""

import re

from ir import MASK, SHIFTS, ICMPS, SELECT, OPS, ir_eval


# ── Expressions C-like (Pratt) ──────────────────────────────────────────────

_EXPR_OPS = {
    "|": (1, "or"), "^": (2, "xor"), "&": (3, "and"),
    ">>": (4, "lshr"), "<<": (4, "shl"), "+": (5, "add"), "-": (5, "sub"),
    "*": (6, "mul"),
}
_CONSTS_RESERVED = {0, 1}


def parse_expr(text, arity=1):
    """Parse une expression infixe C-like → (prog IR, consts).
    Constantes 0 et 1 toujours présentes ; chaque autre constante rejoint le
    pool (les shifts l'utilisent comme quantité)."""
    tokens = re.findall(r"<<|>>|[()]|[-+*&|^~]|x|y|\d+|0x[0-9a-fA-F]+", text.replace(" ", ""))
    consts = [0, 1]
    pos = [0]

    def peek():
        return tokens[pos[0]] if pos[0] < len(tokens) else None

    def take():
        t = peek()
        pos[0] += 1
        return t

    def prim():
        t = take()
        if t == "(":
            e = expr(0)
            assert take() == ")", "parenthèse fermante attendue"
            return e
        if t == "~":
            a = prim()
            return ("xor", a, ("const", MASK))
        if t == "-":
            a = prim()
            if a[0] == "const":
                return ("const", (-a[1]) & MASK)
            return ("sub", ("const", 0), a)
        if t in ("x", "y"):
            return ("var", 0 if t == "x" else 1)
        v = int(t, 0) & MASK
        if v not in consts:
            consts.append(v)
        return ("const", v)

    def expr(minp):
        lhs = prim()
        while True:
            t = peek()
            if t is None or t not in _EXPR_OPS:
                return lhs
            p, op = _EXPR_OPS[t]
            if p < minp:
                return lhs
            take()
            rhs = expr(p + 1)
            if op in ("shl", "lshr"):
                if rhs[0] == "const":
                    amt = rhs[1] & 63
                    if amt not in consts:
                        consts.append(amt)
                    lhs = (op, lhs, ("cref", amt))
                else:
                    raise ValueError("shift par une valeur non constante non supporté")
            else:
                lhs = (op, lhs, rhs)

    def resolve(e):
        if e[0] == "cref":
            return ("const", e[1])
        if e[0] in ("var", "const"):
            return e
        return (e[0],) + tuple(resolve(k) for k in e[1:])

    def fold(e):
        if e[0] in ("var", "const"):
            return e
        kids = [fold(k) for k in e[1:]]
        if e[0] in ("var", "const"):
            return e
        if all(k[0] == "const" for k in kids):
            if e[0] in SHIFTS:
                return ("const", ir_eval(e[0], kids[0][1], kids[1][1] & 63, 0))
            if e[0] == SELECT:
                return ("const", ir_eval(e[0], kids[0][1], kids[1][1], kids[2][1]))
            return ("const", ir_eval(e[0], kids[0][1], kids[1][1], 0))
        return (e[0],) + tuple(kids)

    tree = fold(resolve(expr(0)))
    prog, consts = _linearize(tree, consts, arity)
    return prog, consts, arity


def _linearize(tree, consts, arity):
    def collect(x):
        if x[0] == "const":
            v = x[1] & MASK
            if v not in consts:
                consts.append(v)
        elif x[0] != "var":
            for k in x[1:]:
                collect(k)

    collect(tree)
    prog, memo = [], {}

    def const_reg(v):
        v &= MASK
        if v not in consts:
            consts.append(v)
        return arity + consts.index(v)

    def emit(x):
        if x[0] == "var":
            return x[1]
        if x[0] == "const":
            return const_reg(x[1])
        if x in memo:
            return memo[x]
        if x[0] in SHIFTS:
            r1 = emit(x[1])
            amt = x[2][1] & 63
            prog.append((x[0], r1, const_reg(amt), 0, amt))
        else:
            r1, r2 = emit(x[1]), emit(x[2])
            prog.append((x[0], r1, r2, 0, 0))
        r = arity + len(consts) + len(prog) - 1
        memo[x] = r
        return r

    emit(tree)
    return prog, consts


# ── WebAssembly Text (.wat) ────────────────────────────────────────────────

_WAT_MAP = {"i64.add": "add", "i64.sub": "sub", "i64.mul": "mul", "i64.xor": "xor",
            "i64.and": "and", "i64.or": "or", "i64.shl": "shl", "i64.shr_s": "ashr",
            "i64.shr_u": "lshr", "i64.rotl": "rotl", "i64.rotr": "rotr"}
# Mnémoniques nus tolérés (forme abrégée écrite à la main dans un .wat) :
_WAT_OPS = {**_WAT_MAP, **{v: v for v in _WAT_MAP.values()}}


def parse_wat(text):
    """Extrait la valeur de retour d'une fonction i64 (forme folded) sous
    forme IR. Retourne (prog, consts, n_inputs)."""
    if "(func" not in text:
        raise ValueError("aucune fonction trouvée dans le .wat")
    n_inputs = len(re.findall(r"\(param i64\)", text))
    toks = re.findall(r"\(|\)|[^\s()]+", text)

    def node(i):
        if toks[i] != "(":
            raise ValueError("WAT mal formé")
        head = toks[i + 1]
        if head == "local.get":
            return ("reg", int(toks[i + 2])), i + 4
        if head == "i64.const":
            return ("const", int(toks[i + 2]) & MASK), i + 4
        j = i + 2
        args = []
        while toks[j] != ")":
            if toks[j] == "(":
                a, j = node(j)
                args.append(a)
            else:
                j += 1
        if head in _WAT_OPS:
            return ("op", _WAT_OPS[head], args), j + 1
        if head.startswith("i64.") or head in _WAT_MAP.values():
            raise ValueError(f"instruction WASM non supportée : {head}")
        for a in args:
            if a[0] == "op":
                return a, j + 1
        return ("ignore",), j + 1

    root, _ = node(0)
    if root[0] != "op":
        raise ValueError("aucune expression i64 trouvée dans le .wat")

    consts = [0, 1]
    prog = []

    def const_reg(v):
        v &= MASK
        if v not in consts:
            consts.append(v)
        return n_inputs + consts.index(v)

    def collect(e):
        if e[0] == "const":
            const_reg(e[1])
        elif e[0] == "op":
            for a in e[2]:
                collect(a)

    collect(root)

    def emit(e):
        if e[0] == "reg":
            if e[1] >= n_inputs:
                raise ValueError("local non-paramètre non supporté")
            return e[1]
        if e[0] == "const":
            return const_reg(e[1])
        op, args = e[1], e[2]
        if op in SHIFTS:
            if len(args) != 2 or args[1][0] != "const":
                raise ValueError("shift WASM non constant non supporté")
            amt = args[1][1] & 63
            r1 = emit(args[0])
            prog.append((op, r1, const_reg(amt), 0, amt))
        else:
            if len(args) != 2:
                raise ValueError(f"arité WASM non supportée : {op}")
            r1, r2 = emit(args[0]), emit(args[1])
            prog.append((op, r1, r2, 0, 0))
        r = n_inputs + len(consts) + len(prog) - 1
        return r

    emit(root)
    return prog, consts, n_inputs


# ── LLVM IR (.ll) ──────────────────────────────────────────────────────────

_LL_MAP = {"add": "add", "sub": "sub", "mul": "mul", "xor": "xor", "and": "and",
           "or": "or", "shl": "shl", "lshr": "lshr", "ashr": "ashr"}
_LL_LINE = re.compile(
    r"%([\w.]+)\s*=\s*(\w+)\s+i64\s+(?:%([\w.]+)|(-?\d+))\s*,\s*(?:%([\w.]+)|(-?\d+))")


def parse_ll(text):
    """Extrait les instructions binaires i64 d'un .ll (une fonction, SSA
    linéaire). Retourne (prog, consts, n_inputs)."""
    mparams = re.search(r"define\s+i64\s+@[\w.]+\(([^)]*)\)", text)
    if not mparams:
        raise ValueError("aucune fonction i64 trouvée dans le .ll")
    names = {}
    n_inputs = 0
    for p in mparams.group(1).split(","):
        p = p.strip()
        mm = re.search(r"%([\w.]+)", p)
        if mm:
            names[mm.group(1)] = n_inputs
            n_inputs += 1
    consts = [0, 1]
    regs = dict(names)
    prog = []

    def const_reg(v):
        v &= MASK
        if v not in consts:
            consts.append(v)
        return n_inputs + consts.index(v)

    def reg(name, const):
        if const is not None:
            return const_reg(int(const) & MASK)
        if name not in regs:
            raise ValueError(f"registre LLVM inconnu : %{name}")
        return regs[name]

    for m in _LL_LINE.finditer(text):
        dst, op, s1, c1, s2, c2 = m.groups()
        if op in _LL_MAP:
            for c in (c1, c2):
                if c is not None:
                    const_reg(int(c) & MASK)

    for m in _LL_LINE.finditer(text):
        dst, op, s1, c1, s2, c2 = m.groups()
        if op not in _LL_MAP:
            continue
        ir_op = _LL_MAP[op]
        r1 = reg(s1, c1)
        r2 = reg(s2, c2)
        if ir_op in SHIFTS:
            amt = (int(c2) if c2 is not None else 0) & 63
            prog.append((ir_op, r1, const_reg(amt), 0, amt))
        else:
            prog.append((ir_op, r1, r2, 0, 0))
        regs[dst] = n_inputs + len(consts) + len(prog) - 1
    if not prog:
        raise ValueError("aucune instruction i64 exploitable dans le .ll")
    return prog, consts, n_inputs
