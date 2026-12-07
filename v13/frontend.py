"""V13 — Frontends universels : expressions C-like, WebAssembly Text, LLVM IR.

SOUS-ENSEMBLES STRICTS (V13.2) — chaque frontend refuse explicitement tout ce
qu'il ne modélise pas ; il ne transforme jamais silencieusement une entrée.

- `parse_expr("(x ^ (x & (x - 1)))", arity=1)` → (spec IR, consts, arity)
  Tokenizer strict : hexadécimal/binaire/octal/décimal, rejet de tout token
  inconnu ou restant. `extra_consts` permet au CLI de fusionner le pool
  utilisateur `--consts` avec les constantes littérales de l'expression.

- `parse_wat(text)` : UNE fonction, forme folded, corps = une seule expression
  i64, `(result i64)` obligatoire, `local.get` borné aux paramètres.
  Blocs, boucles, appels, locals mutables, retours multiples : refusés.

- `parse_ll(text)` : UNE fonction, SSA linéaire mono-bloc, instructions
  add/sub/mul/xor/and/or/shl/lshr/ashr i64 SANS flags (nuw/nsw/exact → refus :
  sémantique poison non modélisée par Z/2^64). Les quantités de shift sont
  obligatoirement constantes dans [0,63] (au-delà : poison LLVM, refus).
  La valeur de retour est lue depuis `ret i64 ...` (dead code éliminé) —
  jamais la dernière ligne.

Les constantes rencontrées alimentent le pool de constantes passé au moteur.
Références : bytecodealliance/wasmtime (sémantique WASM i64), AliveToolkit/
alive2 (sémantique LLVM, wrapping + shifts poison), google/souper (IR séparé
de l'encodage SMT).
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

_EXPR_TOKEN_RE = re.compile(
    r"0[xX][0-9a-fA-F]+|0[bB][01]+|0[oO][0-7]+|<<|>>|[()]|[-+*&|^~]|[xy]|[0-9]+"
)


def _tokenize_expr(text):
    """Tokenise sans ignorer les caractères inconnus."""
    if not isinstance(text, str):
        raise TypeError("l'expression doit être une chaîne")
    tokens = []
    cursor = 0
    for match in _EXPR_TOKEN_RE.finditer(text):
        gap = text[cursor:match.start()]
        if gap.strip():
            raise ValueError(f"token invalide : {gap.strip()!r}")
        tokens.append(match.group(0))
        cursor = match.end()
    if text[cursor:].strip():
        raise ValueError(f"token invalide : {text[cursor:].strip()!r}")
    if not tokens:
        raise ValueError("expression vide")
    return tokens


def parse_expr(text, arity=1, extra_consts=None):
    """Parse une expression C-like en IR BitVec64.

    extra_consts permet au CLI d'ajouter un pool de constantes candidates
    sans perdre les constantes littérales de l'expression.
    Les shifts restent à quantité constante dans cette version de l'IR.
    """
    if arity not in (1, 2):
        raise ValueError("arity doit valoir 1 ou 2")

    consts = [0, 1]
    for value in extra_consts or []:
        value = int(value) & MASK
        if value not in consts:
            consts.append(value)

    tokens = _tokenize_expr(text)
    pos = [0]

    def peek():
        return tokens[pos[0]] if pos[0] < len(tokens) else None

    def take():
        token = peek()
        if token is not None:
            pos[0] += 1
        return token

    def prim():
        token = take()
        if token is None:
            raise ValueError("opérande manquant ou expression incomplète")

        if token == "(":
            node = expr(0)
            if take() != ")":
                raise ValueError("parenthèse fermante attendue")
            return node

        if token == "~":
            arg = prim()
            return ("xor", arg, ("const", MASK))

        if token == "-":
            arg = prim()
            if arg[0] == "const":
                return ("const", (-arg[1]) & MASK)
            return ("sub", ("const", 0), arg)

        if token in ("x", "y"):
            index = 0 if token == "x" else 1
            if index >= arity:
                raise ValueError("la variable y exige arity=2")
            return ("var", index)

        if token.lower().startswith(("0x", "0b", "0o")):
            value = int(token, 0) & MASK
        else:
            value = int(token, 10) & MASK
        if value not in consts:
            consts.append(value)
        return ("const", value)

    def expr(min_precedence):
        lhs = prim()
        while True:
            token = peek()
            if token is None or token not in _EXPR_OPS:
                return lhs
            precedence, op = _EXPR_OPS[token]
            if precedence < min_precedence:
                return lhs
            take()
            rhs = expr(precedence + 1)
            if op in ("shl", "lshr"):
                if rhs[0] != "const":
                    raise ValueError("shift par une valeur non constante non supporté")
                amount = rhs[1] & 63
                if amount not in consts:
                    consts.append(amount)
                lhs = (op, lhs, ("cref", amount))
            else:
                lhs = (op, lhs, rhs)

    def resolve(node):
        if node[0] == "cref":
            return ("const", node[1])
        if node[0] in ("var", "const"):
            return node
        return (node[0],) + tuple(resolve(child) for child in node[1:])

    def fold(node):
        if node[0] in ("var", "const"):
            return node
        children = [fold(child) for child in node[1:]]
        if all(child[0] == "const" for child in children):
            if node[0] in SHIFTS:
                return ("const", ir_eval(node[0], children[0][1], children[1][1] & 63, 0))
            if node[0] == SELECT:
                return ("const", ir_eval(node[0], children[0][1], children[1][1], children[2][1]))
            return ("const", ir_eval(node[0], children[0][1], children[1][1], 0))
        return (node[0],) + tuple(children)

    parsed = expr(0)
    if peek() is not None:
        raise ValueError(f"token inattendu après l'expression : {peek()!r}")

    tree = fold(resolve(parsed))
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


# ── WebAssembly Text (.wat) — sous-ensemble strict ─────────────────────────

_WAT_MAP = {"i64.add": "add", "i64.sub": "sub", "i64.mul": "mul", "i64.xor": "xor",
            "i64.and": "and", "i64.or": "or", "i64.shl": "shl", "i64.shr_s": "ashr",
            "i64.shr_u": "lshr", "i64.rotl": "rotl", "i64.rotr": "rotr"}
# Mnémoniques nus tolérés (forme abrégée écrite à la main dans un .wat) :
_WAT_OPS = {**_WAT_MAP, **{v: v for v in _WAT_MAP.values()}}

_WAT_FORBIDDEN = ("(block", "(loop", "(if", "(call", "(local.set", "(local.tee",
                  "(local.declare", "(br", "(return", "(memory", "(table",
                  "(global", "(i32.", "(i64.store", "(i64.load", "(f32.", "(f64.")

_WAT_FUNC_RE = re.compile(r"\(func\b")


def parse_wat(text):
    """Extrait la valeur de retour d'UNE fonction i64 (forme folded) sous
    forme IR. Retourne (prog, consts, n_inputs).

    Sous-ensemble strict : une seule fonction par module, `(result i64)`
    obligatoire, corps = une seule expression folded, `local.get` limité aux
    paramètres. Tout le reste est refusé explicitement.
    """
    n_funcs = len(_WAT_FUNC_RE.findall(text))
    if n_funcs == 0:
        raise ValueError("aucune fonction trouvée dans le .wat")
    if n_funcs > 1:
        raise ValueError(f"{n_funcs} fonctions trouvées : la sélection d'une "
                         "fonction n'est pas supportée — fournir un module à "
                         "fonction unique")

    for bad in _WAT_FORBIDDEN:
        if bad in text:
            raise ValueError(f"construction WASM non supportée : {bad})")

    toks = re.findall(r"\(|\)|[^\s()]+", text)

    def func_span(start):
        depth = 0
        for j in range(start, len(toks)):
            if toks[j] == "(":
                depth += 1
            elif toks[j] == ")":
                depth -= 1
                if depth == 0:
                    return j
        raise ValueError("fonction .wat non fermée")

    fstart = next(i for i, t in enumerate(toks) if t == "func") - 1
    if toks[fstart] != "(":
        raise ValueError("fonction .wat mal formée")
    fend = func_span(fstart)

    # Comptage des paramètres de CETTE fonction (groupés ou non), et type.
    n_inputs = 0
    has_result = False
    j = fstart + 2
    body_start = fend
    while j < fend:
        if toks[j] == "param":
            k = j + 1
            d = 1
            while k < fend and d > 0:
                if toks[k] == "(":
                    d += 1
                elif toks[k] == ")":
                    d -= 1
                k += 1
            inner = toks[j + 1:k - 1]
            types = [t for t in inner if t in ("i64", "i32", "f32", "f64")]
            if any(t != "i64" for t in types):
                raise ValueError("paramètre non-i64 non supporté dans le .wat")
            n_inputs += len(types)
            j = k
            continue
        if toks[j] == "result":
            if toks[j + 1] != "i64":
                raise ValueError("résultat non-i64 non supporté dans le .wat")
            has_result = True
            body_start = j + 3
        j += 1
    if not has_result:
        raise ValueError("aucun (result i64) dans la fonction .wat")
    if n_inputs > 2:
        raise ValueError("plus de deux paramètres i64 non supporté")

    # Corps = une seule expression folded entre body_start et fend.
    def node(i):
        if toks[i] != "(":
            raise ValueError("WAT mal formé")
        head = toks[i + 1]
        if head == "local.get":
            idx = int(toks[i + 2])
            if idx >= n_inputs:
                raise ValueError(f"local.get {idx} hors des {n_inputs} paramètres")
            return ("reg", idx), i + 4
        if head == "i64.const":
            return ("const", int(toks[i + 2], 0) & MASK), i + 4
        if head not in _WAT_OPS:
            if head.startswith("i64.") or head in _WAT_MAP.values():
                raise ValueError(f"instruction WASM non supportée : {head}")
            raise ValueError(f"syntaxe .wat non supportée : {head}")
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
        raise ValueError(f"instruction WASM non supportée : {head}")

    # première s-expr du corps : le sous-ensemble supporté est UNE expression
    # folded commençant par '('
    if body_start >= fend or toks[body_start] != "(":
        raise ValueError("corps .wat non supporté : une expression folded "
                         "entre parenthèses est attendue")
    first = body_start
    root, after = node(first)
    leftover = [t for t in toks[after:fend] if t != ")"]
    if leftover:
        raise ValueError(f"corps .wat non supporté (tokens restants : {leftover[:4]})")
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


# ── LLVM IR (.ll) — sous-ensemble SSA linéaire strict ──────────────────────

_LL_MAP = {"add": "add", "sub": "sub", "mul": "mul", "xor": "xor", "and": "and",
           "or": "or", "shl": "shl", "lshr": "lshr", "ashr": "ashr"}

_LL_INST_RE = re.compile(
    r"^%([\w.]+)\s*=\s*(add|sub|mul|xor|and|or|shl|lshr|ashr)\s+i64\s+"
    r"(?:%([\w.]+)|(-?\d+))\s*,\s*(?:%([\w.]+)|(-?\d+))$")
_LL_RET_RE = re.compile(r"^ret\s+i64\s+(?:%([\w.]+)|(-?\d+))$")
_LL_DEFINE_RE = re.compile(r"define\s+i64\s+@([\w.]+)\s*\(([^)]*)\)\s*\{")
_LL_PARAM_RE = re.compile(r"^i64\s+%([\w.]+)$")

_LL_FORBIDDEN = ("phi", "br ", "switch", "invoke", "call ", "select ",
                 "getelementptr", "load ", "store ", "icmp ", "zext", "sext",
                 "trunc", "alloca", "nuw", "nsw", "exact")


def parse_ll(text):
    """Extrait la fonction retournée d'un .ll (une fonction, un bloc, SSA
    linéaire). Retourne (prog, consts, n_inputs).

    La sortie est lue depuis `ret i64 ...` (slicing arrière, code mort
    éliminé) — JAMAIS la dernière instruction. Flags poison (nuw/nsw/exact),
    shifts dynamiques ou ≥ 64, paramètres non-i64, plusieurs fonctions,
    plusieurs blocs : refus explicites.
    """
    if len(_LL_DEFINE_RE.findall(text)) != 1:
        raise ValueError("le frontend LLVM exige exactement une fonction "
                         "define i64 @ ...")
    for bad in _LL_FORBIDDEN:
        if bad in text:
            raise ValueError(f"construction LLVM non supportée : {bad!r} "
                             "(sémantique non modélisée par l'IR BitVec64)")

    mdef = _LL_DEFINE_RE.search(text)
    open_brace = text.index("{", mdef.start())
    close_brace = text.find("\n}", open_brace)
    if close_brace < 0:
        close_brace = text.find("}", open_brace)
    if close_brace < 0:
        raise ValueError("fonction LLVM non fermée")
    body = text[open_brace + 1:close_brace]

    names = {}
    n_inputs = 0
    for p in mdef.group(2).split(","):
        p = p.strip()
        if not p:
            continue
        mp = _LL_PARAM_RE.match(p)
        if not mp:
            raise ValueError(f"paramètre LLVM non supporté (i64 attendu) : {p!r}")
        names[mp.group(1)] = n_inputs
        n_inputs += 1
    if n_inputs > 2:
        raise ValueError("plus de deux paramètres i64 non supporté")

    consts = [0, 1]
    regs = dict(names)
    prog = []
    ret_operand = None

    def const_reg(v):
        v &= MASK
        if v not in consts:
            consts.append(v)
        return n_inputs + consts.index(v)

    def reg_or_const(name, const):
        if const is not None:
            return const_reg(int(const) & MASK)
        if name not in regs:
            raise ValueError(f"opérande SSA non défini ou inconnu : %{name}")
        return regs[name]

    # Passe 1 : parser TOUTES les instructions et collecter TOUTES les
    # constantes AVANT d'allouer le moindre registre temporaire. Une
    # allocation au fil de l'eau décalerait les indices déjà attribués dès
    # qu'une constante tardive grossit le pool (bug V13.2 : `%a = add %x, 1`
    # puis `%b = add %a, 2` faisait pointer l'opérande %a sur la constante 2).
    parsed = []
    for raw in body.splitlines():
        line = raw.split(";")[0].strip()
        if not line:
            continue
        m = _LL_RET_RE.match(line)
        if m:
            ret_operand = (m.group(1), m.group(2))
            break
        m = _LL_INST_RE.match(line)
        if not m:
            raise ValueError(f"instruction LLVM hors sous-ensemble : {line!r}")
        dst, op, s1, c1, s2, c2 = m.groups()
        ir_op = _LL_MAP[op]
        if ir_op in SHIFTS:
            if c2 is None:
                raise ValueError(f"shift LLVM dynamique non supporté pour %{dst} : "
                                 "l'IR V13 exige une quantité constante")
            amt = int(c2)
            if amt < 0 or amt >= 64:
                raise ValueError(f"shift LLVM hors plage ({amt}) : "
                                 "sémantique poison, refus")
        parsed.append((dst, op, s1, c1, s2, c2))
        if c1 is not None:
            const_reg(int(c1))
        if c2 is not None and _LL_MAP[op] not in SHIFTS:
            const_reg(int(c2))

    # Passe 2 : allocation des registres sur le pool de constantes FINAL.
    for dst, op, s1, c1, s2, c2 in parsed:
        r1 = reg_or_const(s1, c1)
        ir_op = _LL_MAP[op]
        if ir_op in SHIFTS:
            amt = int(c2)
            prog.append((ir_op, r1, const_reg(amt), 0, amt))
        else:
            r2 = reg_or_const(s2, c2)
            prog.append((ir_op, r1, r2, 0, 0))
        regs[dst] = n_inputs + len(consts) + len(prog) - 1

    if ret_operand is None:
        raise ValueError("aucun `ret i64` trouvé dans la fonction LLVM")

    rname, rconst = ret_operand
    if rconst is not None:
        raise ValueError("`ret i64 <constante>` non supporté (l'IR V13 exige "
                         "au moins une instruction)")
    if rname not in regs:
        raise ValueError(f"ret vers un registre inconnu : %{rname}")

    # Slicing arrière : garder uniquement les instructions qui alimentent ret.
    n_base = n_inputs + len(consts)
    ret_reg = regs[rname]
    if ret_reg < n_base:
        raise ValueError("ret vers un simple paramètre/constante non supporté")
    keep = [False] * len(prog)
    keep[ret_reg - n_base] = True
    changed = True
    while changed:
        changed = False
        for i, inst in enumerate(prog):
            if not keep[i]:
                continue
            for r in inst[1:4]:
                if n_base <= r < n_base + len(prog):
                    if not keep[r - n_base]:
                        keep[r - n_base] = True
                        changed = True

    kept = [inst for inst, k in zip(prog, keep) if k]
    if not kept:
        raise ValueError("aucune instruction i64 exploitable dans le .ll")
    return kept, consts, n_inputs
