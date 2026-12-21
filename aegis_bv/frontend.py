"""Aegis-bv V17 — Frontends universels : expressions C-like, WAT, LLVM IR +
SCANNER multi-blocs sur fichiers complets.

SOUS-ENSEMBLES STRICTS — chaque frontend refuse explicitement tout ce qu'il
ne modélise pas ; il ne transforme jamais silencieusement une entrée.

CORRECTIF CRITIQUE V17 (régression V15 du bug V13.2) : les quantités de shift
LLVM étaient collectées en passe 2 (const_reg(amt) APRÈS allocation des
temporaires) — une constante tardive décalait les registres déjà alloués.
Exemple : `%a = add i64 %x, 1` puis `%b = shl i64 %a, 3` faisait pointer %a
sur la constante 3 (vérifié : 255/256 sorties fausses). TOUTES les constantes
(y compris les amts de shift) sont désormais collectées en passe 1, AVANT
toute allocation. Test de régression dédié dans tests/test_v17_regressions.py.

Autres nouveautés :
  • Fermeture des fonctions .ll détectée par regex multiligne (accolade
    fermante indentée tolérée) au lieu d'un find("\n}") fragile.
  • WAT : i64.eq / i64.lt_u / i64.lt_s + select (ordre WASM :
    (select a b c) = c≠0 ? a : b → IR select(r1=c, r2=a, r3=b)).
  • LLVM : icmp eq/ult/slt (i1 typé suivi) + select i1.
  • Scanner multi-blocs : mini-fonctions repassées dans parse_ll/parse_wat
    (validation intégrale réutilisée). Certificats PAR BLOC ; l'équivalence
    du fichier entier n'est PAS revendiquée.

Références : wasmtime (sémantique WASM), alive2 (LLVM wrapping/poison),
google/souper (extraction de coupes pures), regehr/minotaur (slices).
"""

import re

from ir import MASK, SHIFTS, ICMPS, SELECT, OPS, ir_eval, mask_for


# ── Expressions C-like (Pratt) ──────────────────────────────────────────────

_EXPR_OPS = {
    "|": (1, "or"), "^": (2, "xor"), "&": (3, "and"),
    ">>": (4, "lshr"), "<<": (4, "shl"), "+": (5, "add"), "-": (5, "sub"),
    "*": (6, "mul"), "/": (7, "udiv"), "%": (7, "urem"),
}

_EXPR_TOKEN_RE = re.compile(
    r"0[xX][0-9a-fA-F]+|0[bB][01]+|0[oO][0-7]+|<<|>>|[()]|[-+*&|^~/%]|[xy]|[0-9]+"
)


def _tokenize_expr(text):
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


def parse_expr(text, arity=1, extra_consts=None, width=64):
    """Parse une expression C-like en IR BitVec w (défaut 64, identique V13).

    0.6.0 : `y` dans l'expression passe l'arité à 2 automatiquement (au lieu
    de lever ValueError) ; un `--arity 2` explicite reste bien sûr accepté.
    """
    if arity not in (1, 2):
        raise ValueError("arity doit valoir 1 ou 2")
    mask = mask_for(width)
    consts = [0, 1]
    for value in extra_consts or []:
        value = int(value) & mask
        if value not in consts:
            consts.append(value)

    tokens = _tokenize_expr(text)
    if arity == 1 and "y" in tokens:
        arity = 2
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
            return ("xor", arg, ("const", mask))
        if token == "-":
            arg = prim()
            if arg[0] == "const":
                return ("const", (-arg[1]) & mask)
            return ("sub", ("const", 0), arg)
        if token in ("x", "y"):
            index = 0 if token == "x" else 1
            if index >= arity:
                raise ValueError("la variable y exige arity=2")
            return ("var", index)
        if token.lower().startswith(("0x", "0b", "0o")):
            value = int(token, 0) & mask
        else:
            value = int(token, 10) & mask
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
                amount = rhs[1] & (width - 1)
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
                return ("const", ir_eval(node[0], children[0][1],
                                         children[1][1] & (width - 1), 0, width))
            if node[0] == SELECT:
                return ("const", ir_eval(node[0], children[0][1],
                                         children[1][1], children[2][1], width))
            return ("const", ir_eval(node[0], children[0][1],
                                     children[1][1], 0, width))
        return (node[0],) + tuple(children)

    parsed = expr(0)
    if peek() is not None:
        raise ValueError(f"token inattendu après l'expression : {peek()!r}")
    tree = fold(resolve(parsed))
    prog, consts = _linearize(tree, consts, arity, width)
    return prog, consts, arity


def _linearize(tree, consts, arity, width=64):
    mask = mask_for(width)

    def collect(x):
        if x[0] == "const":
            v = x[1] & mask
            if v not in consts:
                consts.append(v)
        elif x[0] != "var":
            for k in x[1:]:
                collect(k)

    collect(tree)
    prog = []
    memo = {}

    def const_reg(v):
        v &= mask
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
            amt = x[2][1] & (width - 1)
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

_WAT_MAP = {"i64.add": "add", "i64.sub": "sub", "i64.mul": "mul",
            "i64.xor": "xor", "i64.and": "and", "i64.or": "or",
            "i64.shl": "shl", "i64.shr_s": "ashr", "i64.shr_u": "lshr",
            "i64.rotl": "rotl", "i64.rotr": "rotr",
            "i64.div_u": "udiv", "i64.rem_u": "urem",
            "i64.eq": "icmpeq", "i64.lt_u": "icmpult", "i64.lt_s": "icmpslt"}
_WAT_OPS = {**_WAT_MAP, **{v: v for v in _WAT_MAP.values()},
            "select": "select"}

_WAT_FORBIDDEN = ("(block", "(loop", "(if", "(call", "(local.set", "(local.tee",
                  "(local.declare", "(br", "(return", "(memory", "(table",
                  "(global", "(i32.", "(i64.store", "(i64.load", "(f32.", "(f64.")

_WAT_FUNC_RE = re.compile(r"\(func\b")


def parse_wat(text):
    """UNE fonction i64 folded → (prog, consts, n_inputs). icmp/select
    acceptés ; tout le reste hors sous-ensemble est refusé explicitement."""
    n_funcs = len(_WAT_FUNC_RE.findall(text))
    if n_funcs == 0:
        raise ValueError("aucune fonction trouvée dans le .wat")
    if n_funcs > 1:
        raise ValueError(f"{n_funcs} fonctions trouvées : la sélection d'une "
                         "fonction n'est pas supportée — fournir un module à "
                         "fonction unique (ou utiliser --scan-file)")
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
        return ("op", _WAT_OPS[head], args), j + 1

    if body_start >= fend or toks[body_start] != "(":
        raise ValueError("corps .wat non supporté : une expression folded "
                         "entre parenthèses est attendue")
    root, after = node(body_start)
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
        elif op == SELECT:
            # WASM : (select a b c) = c≠0 ? a : b → IR (cond=c, vrai=a, faux=b)
            if len(args) != 3:
                raise ValueError("select WASM exige 3 opérandes")
            ra, rb, rc = emit(args[0]), emit(args[1]), emit(args[2])
            prog.append((SELECT, rc, ra, rb, 0))
        else:
            if len(args) != 2:
                raise ValueError(f"arité WASM non supportée : {op}")
            r1, r2 = emit(args[0]), emit(args[1])
            prog.append((op, r1, r2, 0, 0))
        return n_inputs + len(consts) + len(prog) - 1

    emit(root)
    return prog, consts, n_inputs


# ── LLVM IR (.ll) — sous-ensemble SSA linéaire strict + icmp/select ────────

_LL_MAP = {"add": "add", "sub": "sub", "mul": "mul", "xor": "xor",
           "and": "and", "or": "or", "shl": "shl", "lshr": "lshr",
           "ashr": "ashr", "udiv": "udiv", "urem": "urem"}
_LL_ICMP_MAP = {"eq": "icmpeq", "ult": "icmpult", "slt": "icmpslt"}
# 0.5.4 — décomposition des 10 prédicats icmp LLVM sur les 3 opérations IR.
# ("eq"/"ult"/"slt"/"ult_r"/"slt_r", inverser_le_résultat) : _r = opérandes
# permutés ; inverser = xor 1 (le résultat icmp est exactement 0/1).
_LL_ICMP_DECOMP = {
    "eq": ("eq", False), "ne": ("eq", True),
    "ult": ("ult", False), "uge": ("ult", True),
    "ugt": ("ult_r", False), "ule": ("ult_r", True),
    "slt": ("slt", False), "sge": ("slt", True),
    "sgt": ("slt_r", False), "sle": ("slt_r", True),
}

_LL_SCALAR_TYPES = ("i8", "i16", "i32", "i64", "i128")
_LL_VECTOR_RE = r"<(?:4|8|16|32|64)\s+x\s+i(?:8|16|32|64)>"
_LL_VALUE_TYPE_RE = r"(?:i(?:8|16|32|64|128)|" + _LL_VECTOR_RE + ")"

_LL_INST_RE = re.compile(
    r"^%([\w.]+)\s*=\s*(add|sub|mul|xor|and|or|shl|lshr|ashr|udiv|urem)"
    r"\s+(?:(?:nuw|nsw|exact|disjoint)\s+)*(?:"
    + _LL_VALUE_TYPE_RE + r")\s+"
    r"(?:%([\w.]+)|(-?\d+))\s*,\s*(?:%([\w.]+)|(-?\d+))$")
_LL_ICMP_RE = re.compile(
    r"^%([\w.]+)\s*=\s*icmp\s+(eq|ult|slt|ne|uge|ugt|ule|sge|sgt|sle)\s+"
    r"(?:"
    + _LL_VALUE_TYPE_RE + r"|ptr)\s+(?:%([\w.]+)|(-?\d+))"
    r"\s*,\s*(?:%([\w.]+)|(-?\d+))$")
_LL_SELECT_RE = re.compile(
    r"^%([\w.]+)\s*=\s*select\s+i1\s+%([\w.]+)\s*,\s*(?:"
    + _LL_VALUE_TYPE_RE + r"|ptr)\s+(?:%([\w.]+)|(-?\d+))"
    r"\s*,\s*(?:"
    + _LL_VALUE_TYPE_RE + r"|ptr)\s+(?:%([\w.]+)|(-?\d+))$")
_LL_CONV_RE = re.compile(
    r"^%([\w.]+)\s*=\s*(zext|sext|trunc|bitcast|ptrtoint|inttoptr)\s+"
    r"(?:"
    + _LL_VALUE_TYPE_RE + r"|ptr)\s+(?:%([\w.]+)|(-?\d+))"
    r"\s*to\s+(?:"
    + _LL_VALUE_TYPE_RE + r"|ptr)$")
_LL_GEP_RE = re.compile(
    r"^%([\w.]+)\s*=\s*getelementptr\s+"
    r"((?:(?:inbounds|inrange|nuw)\s+)*)(.+)$")
_LL_CONV_TYPE_RE = re.compile(
    r"=\s*(zext|sext|trunc|bitcast)\s+"
    r"(i(?:8|16|32|64|128)|<[^>]+>)\s+(?:%[\w.]+|-?\d+)"
    r"\s*to\s+(i(?:8|16|32|64|128)|<[^>]+>)")


def _ll_ty_size(ty):
    """Taille en OCTETS d'un type LLVM simple (scalaire, vecteur, tableau),
    ou None si indéterminable sans data-layout (struct, i1, type nommé,
    flottant). Les structs sont refusés : le padding dépend du layout
    cible — jamais approximé."""
    if ty.kind == "int":
        return ty.size // 8 if ty.size >= 8 and ty.size % 8 == 0 else None
    if ty.kind == "vec":
        if ty.inner is None or ty.inner.kind != "int":
            return None
        bits = ty.inner.size * ty.size
        return bits // 8 if bits >= 8 and bits % 8 == 0 else None
    if ty.kind == "array":
        inner = _ll_ty_size(ty.inner)
        return None if inner is None else inner * ty.size
    return None


def _ll_conv_types(line):
    """(op, src_type, dst_type) d'une conversion, ou None."""
    m = _LL_CONV_TYPE_RE.search(line)
    if m is None:
        return None
    return m.group(1), m.group(2), m.group(3)


def _ll_sext_const(v, src_w):
    """Extension de signe d'une constante vers 64 bits."""
    m = (1 << src_w) - 1
    v &= m
    if v & (1 << (src_w - 1)):
        v -= (1 << src_w)
    return v & MASK
_LL_FREEZE_RE = re.compile(
    r"^%([\w.]+)\s*=\s*freeze\s+(?:"
    + _LL_VALUE_TYPE_RE
    + r")\s+(?:%([\w.]+)|(-?\d+)|(poison|undef))$")
_LL_RET_RE = re.compile(
    r"^ret\s+(?:"
    + _LL_VALUE_TYPE_RE + r")\s+(?:%([\w.]+)|(-?\d+))$")
_LL_DEFINE_RE = re.compile(
    r"define\s+(?:(?:[\w-]+)\s+)*?(?:"
    + _LL_VALUE_TYPE_RE + r")\s+@([\w.$-]+)\s*"
    r"\(([^)]*)\)[^{}]*\{")
_LL_PARAM_RE = re.compile(
    r"^(?:noundef\s+)?(?:range\([^)]*\)\s*)?(?:"
    + _LL_VALUE_TYPE_RE + r"|ptr)\s+(?:noundef\s+)?(?:align\s+\d+\s+)?"
    r"%([\w.]+)$")
_LL_CLOSE_RE = re.compile(r"(?m)^\s*\}")

_LL_FORBIDDEN = ("phi", "br ", "switch", "invoke", "call ",
                 "load ", "store ", "alloca")

_LL_LABEL_LINE_RE = re.compile(r"^([\w.$-]+):\s*$")
_LL_BR_COND_RE = re.compile(
    r"^br\s+i1\s+%([\w.]+)\s*,\s*label\s*%([\w.$-]+)\s*,"
    r"\s*label\s*%([\w.$-]+)$")
_LL_BR_UNCOND_RE = re.compile(r"^br\s+label\s*%([\w.$-]+)$")
_LL_PHI_RE = re.compile(
    r"^%([\w.]+)\s*=\s*phi\s+(i(?:8|16|32|64|128)|ptr)\s+(.+)$")
_LL_PHI_ARM_RE = re.compile(
    r"\[\s*(?:%([\w.]+)|(-?\d+))\s*,\s*%([\w.$-]+)\s*\]")
_LL_DIV_RE = re.compile(
    r"=\s*(?:nuw\s+|nsw\s+|exact\s+)*(?:udiv|urem|sdiv|srem)\b")
_LL_NAME_RE = re.compile(r"%([\w.]+)")


def _ll_split_blocks(body):
    """Corps de fonction → liste de blocs [(label|None, [lignes])] dans
    l'ordre du fichier. Le bloc d'entrée (sans label) est premier."""
    blocks = []
    cur_label = None
    cur = []
    for raw in body.splitlines():
        line = raw.split(";")[0].strip()
        if not line:
            continue
        ml = _LL_LABEL_LINE_RE.match(line)
        if ml:
            if cur or cur_label is not None:
                blocks.append((cur_label, cur))
            cur_label = ml.group(1)
            cur = []
            continue
        cur.append(line)
    blocks.append((cur_label, cur))
    return blocks


def _lower_ll_cfg(body, params):
    """0.5.3 — abaisse un CFG ACYCLIQUE borné aux DIAMANTS en SSA linéaire.

    Formes supportées (sinon refus fail-closed explicite) :
    • bloc linéaire unique (cfg=linear) ;
    • enchaînement de diamants `entry → {T,F} → J` (cfg=diamond) : les
      bras sont émis séquentiellement avec renommage SSA frais, chaque
      `phi` de la jointure (plusieurs phi simultanés supportés, type iN ou
      ptr) est abaissé en `select i1 %c, vT, vF` ;
    • triangle (bras vide : un prédécesseur de la jointure est le bloc du
      branchement lui-même, phi multi-edge de fait).

    L'abaissement est SAIN parce que l'IR modélisé est PUR (aucune mémoire,
    aucun effet de bord) : exécuter les deux bras puis sélectionner est
    équivalent au branchement — SAUF pour les instructions poison
    (udiv/urem/sdiv/srem à diviseur symbolique), REFUSÉES dans les bras
    (exécution spéculative jamais prouvée ici).

    REFUS explicites : back-edge/boucle (`loop/back-edge not modeled`),
    diamant imbriqué dans un bras, bras avec `ret`, phi à plus de 2
    prédécesseurs ou multi-edge (même label deux fois), phi dont les
    prédécesseurs ne correspondent pas aux branches, valeur définie dans
    un bras et utilisée hors phi, bras partagé par plusieurs
    prédécesseurs, ordre de blocs non topologique, br inconditionnel non
    linéaire. Rien n'est approximé.
    """
    blocks = _ll_split_blocks(body)
    if not blocks:
        raise ValueError("corps de fonction LLVM vide")
    has_cfg = any(lbl is not None for lbl, _ in blocks) or len(blocks) > 1
    if not has_cfg:
        only = blocks[0][1]
        if only and (_LL_BR_COND_RE.match(only[-1])
                     or _LL_BR_UNCOND_RE.match(only[-1])):
            raise ValueError(
                "br en fin de fonction sans bloc cible — refus fail-closed")
        return [l for l in only if not _LL_LABEL_LINE_RE.match(l)], "linear"

    by_label = {}
    for i, (lbl, lines) in enumerate(blocks):
        if lbl is None:
            if i != 0:
                raise ValueError("bloc sans label en position non-entrée")
            continue
        if lbl in by_label:
            raise ValueError(f"label LLVM dupliqué : %{lbl}")
        by_label[lbl] = i
    for i, (_lbl, lines) in enumerate(blocks):
        if not lines:
            raise ValueError(f"bloc LLVM vide (position {i})")

    taken = set(params) | set(_LL_NAME_RE.findall(body))
    defined = set(params)
    out = []
    skipped = set()
    merge_done = set()
    arm_defs = {}
    shape = {"v": "linear"}

    def fresh(name):
        cand = name
        while cand in taken:
            cand += ".b"
        taken.add(cand)
        return cand

    def rewrite(line, ren, reject, ctx):
        def sub(m):
            n = m.group(1)
            if n in ren:
                return "%" + ren[n]
            if n in reject:
                raise ValueError(
                    f"{ctx} : %{n} est défini dans une branche du diamant "
                    "et utilisé sans phi — refus fail-closed")
            return m.group(0)
        return _LL_NAME_RE.sub(sub, line)

    def emit_fixed(fixed):
        out.append(fixed)
        md = re.match(r"^%([\w.]+)\s*=", fixed)
        if md:
            defined.add(md.group(1))

    def label_refs(name):
        n = 0
        for _j, (_lbl, blines) in enumerate(blocks):
            for line in blines:
                if re.search(r"label\s*%" + re.escape(name) + r"\b", line):
                    n += 1
        return n

    def handle_seq(i, ctx_lbl, lines, nxt_label, nxt_idx):
        """Émet une séquence linéaire ; la DERNIÈRE ligne peut être un
        terminateur (br conditionnel → diamant, br inconditionnel →
        fallthrough, ret). nxt_label/nxt_idx = bloc suivant dans l'ordre
        du fichier (pour valider le fallthrough)."""
        last = lines[-1]
        mbr = _LL_BR_COND_RE.match(last)
        if mbr is None:
            mu = _LL_BR_UNCOND_RE.match(last)
            if mu is not None:
                tgt = mu.group(1)
                if tgt == nxt_label and by_label.get(tgt) == nxt_idx:
                    for line in lines[:-1]:
                        emit_fixed(rewrite(line, {}, arm_defs,
                                           f"bloc %{ctx_lbl}"))
                    return
                if by_label.get(tgt, -1) <= i:
                    raise ValueError(
                        f"boucle/back-edge vers %{tgt} non modélisée "
                        "(loop/back-edge not modeled — 0.5.3 : SSA "
                        "acyclique seulement) — refus fail-closed")
                raise ValueError(
                    f"br inconditionnel non linéaire vers %{tgt} non "
                    "supporté — refus fail-closed")
            for line in lines:
                emit_fixed(rewrite(line, {}, arm_defs, f"bloc %{ctx_lbl}"))
            return

        cond, l1, l2 = mbr.groups()
        for line in lines[:-1]:
            emit_fixed(rewrite(line, {}, arm_defs, f"bloc %{lbl}"))
        if l1 == l2:
            raise ValueError(
                f"br conditionnel vers deux fois %{l1} non supporté")
        i1, i2 = by_label.get(l1), by_label.get(l2)
        if i1 is None or i2 is None:
            raise ValueError(
                f"br conditionnel vers un label inconnu (%{l1} / %{l2})")
        if i1 <= i or i2 <= i:
            raise ValueError(
                "boucle/back-edge non modélisée (loop/back-edge not "
                "modeled — 0.5.3 : SSA acyclique seulement) — refus "
                "fail-closed")
        shape["v"] = "diamond"
        t1, t2 = blocks[i1][1][-1], blocks[i2][1][-1]
        m1 = _LL_BR_UNCOND_RE.match(t1)
        m2 = _LL_BR_UNCOND_RE.match(t2)
        if m1 is not None and m1.group(1) == l2:
            merge_i, preds = i2, ((l1, i1), (lbl, None))
        elif m2 is not None and m2.group(1) == l1:
            merge_i, preds = i1, ((lbl, None), (l2, i2))
        elif m1 is not None and m2 is not None and m1.group(1) == m2.group(1) \
                and by_label.get(m1.group(1), -1) > max(i1, i2):
            merge_i, preds = by_label[m1.group(1)], ((l1, i1), (l2, i2))
        else:
            for mi, ai in ((m1, i1), (m2, i2)):
                if mi is not None and by_label.get(mi.group(1), -1) <= ai:
                    raise ValueError(
                        "boucle/back-edge non modélisée (loop/back-edge "
                        "not modeled — 0.5.3 : SSA acyclique seulement) — "
                        "refus fail-closed")
            raise ValueError(
                "CFG non reconnu (diamant imbriqué dans un bras, bras avec "
                "ret, ou pas un diamant simple entry → {T,F} → J) — refus "
                "fail-closed")
        merge_lbl = blocks[merge_i][0]
        if merge_lbl in merge_done:
            raise ValueError(
                f"jointure %{merge_lbl} partagée par plusieurs diamants "
                "— refus fail-closed")
        merge_done.add(merge_lbl)
        arm_is = [ai for _pl, ai in preds if ai is not None]
        for ai in arm_is:
            arm_lbl = blocks[ai][0]
            if label_refs(arm_lbl) > 1:
                raise ValueError(
                    f"bras %{arm_lbl} partagé par plusieurs prédécesseurs "
                    "— refus fail-closed")
        if cond not in defined:
            raise ValueError(
                f"condition de branchement %{cond} non définie avant le "
                "diamant — refus fail-closed")
        for pl, ai in preds:
            if ai is None:
                continue
            arm_lbl = blocks[ai][0]
            for line in blocks[ai][1][:-1]:
                if _LL_DIV_RE.search(line):
                    raise ValueError(
                        f"division (poison) dans le bras %{arm_lbl} : "
                        "l'exécution spéculative des deux bras n'est pas "
                        "prouvée pour les instructions poison — refus "
                        "fail-closed")
        ren_by_arm = {}
        for _pl, ai in sorted(preds, key=lambda p: p[1] or 10 ** 9):
            if ai is None:
                continue
            arm_lbl = blocks[ai][0]
            body_lines = blocks[ai][1][:-1]
            reject = {n: lb for n, lb in arm_defs.items() if lb != arm_lbl}
            ren = {}
            for line in body_lines:
                md = re.match(r"^%([\w.]+)\s*=", line)
                if md:
                    ren[md.group(1)] = fresh(md.group(1))
            for line in body_lines:
                emit_fixed(rewrite(line, ren, reject, f"bras %{arm_lbl}"))
            for orig in ren:
                arm_defs[orig] = arm_lbl
            ren_by_arm[arm_lbl] = ren
        skipped.update(blocks[ai][0] for _pl, ai in preds if ai is not None)
        skipped.add(merge_lbl)

        mlines = blocks[merge_i][1]
        j = 0
        while j < len(mlines) and _LL_PHI_RE.match(mlines[j]):
            j += 1
        for k in range(j):
            line = mlines[k]
            mp = _LL_PHI_RE.match(line)
            dst, ty, arms_txt = mp.groups()
            arms = _LL_PHI_ARM_RE.findall(arms_txt)
            if len(arms) != 2:
                raise ValueError(
                    f"phi %{dst} à {len(arms)} prédécesseurs non supporté "
                    "(0.5.3 : diamants acycliques seulement) — refus "
                    "fail-closed")
            (v1, c1, p1), (v2, c2, p2) = arms
            v1 = v1 or None
            v2 = v2 or None
            c1 = c1 or None
            c2 = c2 or None
            if p1 == p2:
                raise ValueError(
                    f"phi %{dst} multi-edge (%{p1} deux fois) non supporté "
                    "— refus fail-closed")
            arms_by_pred = {p1: (v1, c1), p2: (v2, c2)}
            resolved = {}
            unmatched = []
            for pl, _ai in preds:
                if pl in arms_by_pred:
                    resolved[pl] = arms_by_pred.pop(pl)
                else:
                    unmatched.append(pl)
            if len(unmatched) == 1 and len(arms_by_pred) == 1:
                resolved[unmatched[0]] = arms_by_pred.popitem()[1]
            elif unmatched or arms_by_pred:
                raise ValueError(
                    f"phi %{dst} : prédécesseurs {[p1, p2]} ne correspondent "
                    "pas aux branches du diamant — refus fail-closed")
            vals = []
            for pl, ai in preds:
                v, c = resolved[pl]
                if ai is not None:
                    ren = ren_by_arm[blocks[ai][0]]
                    if v is not None and v in ren:
                        vals.append("%" + ren[v])
                        continue
                if v is None:
                    vals.append(c)
                    continue
                if v in defined and v not in arm_defs:
                    vals.append("%" + v)
                    continue
                raise ValueError(
                    f"phi %{dst} : valeur %{v} du prédécesseur %{pl} non "
                    "résolue (définie dans une autre branche ?) — refus "
                    "fail-closed")
            emit_fixed(f"%{dst} = select i1 %{cond}, {ty} {vals[0]}, "
                       f"{ty} {vals[1]}")
        rest = mlines[j:]
        if rest:
            nxt = blocks[merge_i + 1][0] if merge_i + 1 < len(blocks) else None
            handle_seq(merge_i, merge_lbl, rest, nxt, merge_i + 1)

    for i in range(len(blocks)):
        lbl, lines = blocks[i]
        if lbl is not None and lbl in skipped:
            continue
        nxt = blocks[i + 1][0] if i + 1 < len(blocks) else None
        handle_seq(i, lbl or "entry", lines, nxt, i + 1)
    return out, shape["v"]



def _ll_close_brace(text, open_brace):
    """Accolade fermante : regex multiligne (indentation tolérée), repli find."""
    m = _LL_CLOSE_RE.search(text, open_brace + 1)
    if m:
        return m.start()
    return text.find("}", open_brace + 1)


def parse_ll(text, return_cfg=False):
    """UNE fonction LLVM → (prog, consts, n_inputs[, cfg]).

    0.5.3 : SSA linéaire OU CFG acyclique borné aux DIAMANTS (`br i1` +
    `phi` abaissés en select par _lower_ll_cfg, plusieurs phi simultanés,
    triangles à bras vide, enchaînement de diamants ; back-edges/boucles,
    diamants imbriqués, phi à >2 prédécesseurs et valeurs de bras hors phi
    REFUSÉS explicitement). `return_cfg=True` renvoie un 4-tuple dont le
    dernier élément est cfg="linear"|"diamond" (champ [TCB] du pipeline).

    getelementptr accepté comme ARITHMÉTIQUE D'ADRESSES PURE (base +
    Σ idx_k·sizeof(ty_k) sur BitVec 64, scalaires/vecteurs/tableaux) ;
    `inbounds` est accepté comme choix documenté — le pipeline ne produit
    que des réécritures d'équivalence, la précondition du programme
    original est préservée et aucune hypothèse d'inbounds n'est ajoutée
    par Aegis. Les accès mémoire (load/store), struct (padding dépendant
    du data-layout), indices non-i64 et ret d'un pointeur restent REFUSÉS
    (fail-closed). Deux passes : TOUTES les constantes (y compris les
    quantités de shift — correctif V17) collectées AVANT toute allocation.
    Slicing arrière depuis `ret i64`."""
    import os as _osf
    if _osf.environ.get("AEGIS_LLVM_FLAGS") == "1":
        # V21.3 chantier 12 : diamants + nsw/nuw/exact retires AVANT le garde
        # _LL_FORBIDDEN ; la preuve conditionnelle est construite par
        # l'appelant via llvm_flags.build_conditional_lean. Sans l'opt-in,
        # comportement V20 identique (refus).
        from llvm_flags import preprocess_ll
        text, _hyps, _nd = preprocess_ll(text)
    if len(_LL_DEFINE_RE.findall(text)) != 1:
        raise ValueError("le frontend LLVM exige exactement une fonction "
                         "define i64 @ ... (ou utiliser --scan-file)")
    # 0.4.8 — intrinsèques LLVM standards i64 abaissés en IR pur AVANT le
    # garde _LL_FORBIDDEN (call → linéaire). Rien d'abaissable → texte
    # inchangé ; un appel non supporté reste tel quel et sera refusé
    # ci-dessous (fail-closed).
    try:
        from ll_ast import lower_llvm_intrinsics
        text = lower_llvm_intrinsics(text)
    except Exception:
        pass

    mdef = _LL_DEFINE_RE.search(text)
    open_brace = text.index("{", mdef.start())
    close_brace = _ll_close_brace(text, open_brace)
    if close_brace < 0:
        raise ValueError("fonction LLVM non fermée")
    body = text[open_brace + 1:close_brace]

    names = {}
    types = {}
    n_inputs = 0
    for p in mdef.group(2).split(","):
        p = p.strip()
        if not p:
            continue
        mp = _LL_PARAM_RE.match(p)
        if not mp:
            raise ValueError(f"paramètre LLVM non supporté : {p!r}")
        names[mp.group(1)] = n_inputs
        if re.match(r"^(?:noundef\s+|align\s+\d+\s+|range\([^)]*\)\s+)*ptr\b",
                    p):
            types[mp.group(1)] = "ptr"
        else:
            type_match = re.match(r"(i(?:8|16|32|64|128)|<[^>]+>)", p)
            types[mp.group(1)] = type_match.group(1) if type_match else "i64"
        n_inputs += 1
    if n_inputs > 6:
        raise ValueError("plus de six paramètres LLVM non supporté")

    # 0.5.3 — CFG acyclique borné aux diamants abaissé en SSA linéaire
    # (phi → select, bras séquentiels renommés) AVANT le garde
    # _LL_FORBIDDEN : un diamant bien formé ne déclenche plus le refus
    # phi/br ; toute forme non reconnue est refusée explicitement par
    # _lower_ll_cfg (jamais approximée). Le garde conserve phi/br comme
    # filet : rien ne doit subsister après abaissement.
    body_lines, cfg = _lower_ll_cfg(body, set(names))
    lowered_text = "\n".join(body_lines)
    for bad in _LL_FORBIDDEN:
        if bad in lowered_text:
            raise ValueError(f"construction LLVM non supportée : {bad!r} "
                             "(sémantique non modélisée par l'IR BitVec)")
    if return_cfg:
        return _parse_ll_linear(body_lines, names, types, n_inputs, cfg)
    prog, consts, nn, _cfg = _parse_ll_linear(body_lines, names, types,
                                              n_inputs, cfg)
    return prog, consts, nn


def _parse_ll_linear(body_lines, names, types, n_inputs, cfg):
    """Passe 1 + passe 2 + DCE sur un corps DÉJÀ abaissé en SSA linéaire
    (sortie de _lower_ll_cfg). Renvoie (prog, consts, n_inputs, cfg)."""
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
        r = regs.get(name)
        if r is None:
            raise ValueError(f"opérande SSA non défini ou inconnu : %{name}")
        return r

    def require_i64(name, const, ctx):
        typ = types.get(name)
        if const is None and typ not in (
                "i8", "i16", "i32", "i64", "i128", "ptr") \
                and not (isinstance(typ, str) and typ.startswith("<")):
            raise ValueError(f"{ctx} : %{name} n'a pas un type entier supporté")

    parsed = []
    for raw in body_lines:
        line = raw.split(";")[0].strip()
        if not line:
            continue
        if re.match(r"^[\w.$-]+:\s*$", line):
            continue
        m = _LL_RET_RE.match(line)
        if m:
            ret_operand = (m.group(1), m.group(2))
            break
        m = _LL_CONV_RE.match(line)
        if m:
            dst, op, s1, c1 = m.groups()
            if op in ("ptrtoint", "inttoptr"):
                # Adresses = BitVec 64 : ptrtoint/inttoptr sont des alias
                # purs (aucune troncation, la largeur du pointeur est 64).
                if c1 is not None:
                    regs[dst] = const_reg(int(c1) & MASK)
                elif s1 in regs:
                    parsed.append(("palias", dst, s1))
                    regs[dst] = None
                else:
                    raise ValueError(
                        f"{op} vers %{dst} : registre %{s1} inconnu")
                types[dst] = "i64" if op == "ptrtoint" else "ptr"
                continue
            if op == "bitcast" and types.get(s1) == "ptr" and c1 is None:
                if s1 not in regs:
                    raise ValueError(
                        f"conversion vers %{dst} : registre %{s1} inconnu")
                parsed.append(("palias", dst, s1))
                regs[dst] = None
                types[dst] = "ptr"
                continue
            conv = _ll_conv_types(line)
            # 0.5.6 — i128 : refus permanent (ne tient pas dans l'IR
            # interne 64 bits, source ou destination).
            if conv and "i128" in (conv[1], conv[2]):
                raise ValueError(
                    "i128 : ne tient pas dans l'IR interne 64 bits — "
                    "refus fail-closed")
            # 0.4.1 — sémantique RÉELLE des conversions scalaires iN (N < 64) :
            # l'IR interne est 64 bits ; un alias pur faussait les blocs qui
            # mélangent i32 et i64. zext/trunc → masque sur la largeur source ;
            # sext → extension de signe arithmétique (xor/sub sur le bit de
            # signe). bitcast et largeurs égales restent des alias gratuits.
            src_t = conv[1] if conv else "i64"
            scalar_src = re.fullmatch(r"i(\d+)", src_t)
            src_w = int(scalar_src.group(1)) if scalar_src else None
            if c1 is not None:
                if scalar_src and src_w < 64 and op in ("zext", "trunc"):
                    regs[dst] = const_reg(int(c1) & ((1 << src_w) - 1))
                elif scalar_src and src_w < 64 and op == "sext":
                    regs[dst] = const_reg(_ll_sext_const(int(c1), src_w))
                else:
                    regs[dst] = const_reg(int(c1) & MASK)
            elif s1 not in regs:
                raise ValueError(f"conversion vers %{dst} : registre %{s1} inconnu")
            else:
                # Passe 1 : les constantes de masque/signe sont collectées ICI
                # (invariant V17 : TOUTES les constantes avant toute
                # allocation) ; le placeholder regs[dst] est écrasé par la
                # passe 2, qui émet les instructions dans l'ordre SSA.
                if scalar_src and src_w < 64 and op in ("zext", "trunc", "sext"):
                    const_reg((1 << src_w) - 1)
                    if op == "sext":
                        const_reg(1 << (src_w - 1))
                regs[dst] = regs[s1]
                parsed.append(("conv", dst, op, s1, None, src_w))
            dest_type = re.search(r"\bto\s+((?:i(?:8|16|32|64|128))|<[^>]+>|"
                                  r"ptr)", line)
            types[dst] = dest_type.group(1) if dest_type else "i64"
            continue
        m = _LL_FREEZE_RE.match(line)
        if m:
            dst, s1, c1, token = m.groups()
            if c1 is None and types.get(s1) == "ptr":
                raise ValueError(
                    f"freeze %{dst} sur un pointeur non supporté — "
                    "utiliser ptrtoint d'abord")
            if token:
                regs[dst] = const_reg(0)
            elif c1 is None:
                if s1 not in regs:
                    raise ValueError(f"freeze %{dst} : registre %{s1} inconnu")
                parsed.append(("falias", dst, s1))
                regs[dst] = None
            else:
                regs[dst] = const_reg(int(c1) & MASK)
            types[dst] = "i64"
            continue
        m = _LL_INST_RE.match(line)
        if m:
            dst, op, s1, c1, s2, c2 = m.groups()
            if (c1 is None and types.get(s1) == "ptr") or \
                    (c2 is None and types.get(s2) == "ptr"):
                raise ValueError(
                    f"%{dst} : arithmétique directe sur un pointeur non "
                    "supportée — utiliser getelementptr, puis ptrtoint")
            # 0.5.6 — abaissage FIDÈLE des largeurs i8/i16/i32 : valeur iN
            # représentée zero-extend sur 64 bits (dans [0, 2^w)) ; les
            # constantes sont masquées à la largeur ICI (invariant V17) et
            # les résultats des ops non fermées sont masqués en passe 2.
            # i128 ne tient pas dans l'IR interne 64 bits : refus permanent.
            mt = _LL_BIN_TYPE_RE.match(line)
            w = int(mt.group(1)[1:]) if mt else 64
            if w == 128:
                raise ValueError(
                    "i128 : ne tient pas dans l'IR interne 64 bits — "
                    "refus fail-closed")
            mw = (1 << w) - 1 if w < 64 else None
            if mw is not None:
                const_reg(mw)
                if op == "ashr":
                    # 0.5.7 — le trick sext de la passe 2 a besoin du bit
                    # de signe : constante collectée ICI (invariant V17 —
                    # aucune croissance du pool en passe 2, elle décalerait
                    # la numérotation des registres déjà émis).
                    const_reg(1 << (w - 1))
            ir_op = _LL_MAP[op]
            if ir_op in SHIFTS:
                if c2 is None:
                    raise ValueError(f"shift LLVM dynamique non supporté pour %{dst} : "
                                     "l'IR exige une quantité constante")
                amt = int(c2)
                if amt < 0 or amt >= 64 or (mw is not None and amt >= w):
                    raise ValueError(f"shift LLVM hors plage ({amt}) : "
                                     "sémantique poison, refus")
                # CORRECTIF V17 : la quantité de shift est une constante du
                # pool FINAL — collectée en passe 1, jamais en passe 2.
                const_reg(amt)
            if ir_op in ("udiv", "urem") and c2 is not None and int(c2) == 0:
                raise ValueError(f"division LLVM par la constante 0 pour %{dst} : "
                                 "sémantique poison, refus")
            require_i64(s1, c1, f"%{dst}")
            if ir_op not in SHIFTS:
                require_i64(s2, c2, f"%{dst}")
            if mw is not None:
                if c1 is not None:
                    c1 = int(c1) & mw
                    const_reg(c1)
                if c2 is not None:
                    c2 = int(c2) & mw
                    const_reg(c2)
            else:
                if c1 is not None:
                    const_reg(int(c1))
                if c2 is not None and ir_op not in SHIFTS:
                    const_reg(int(c2))
            parsed.append(("bin", dst, op, s1, c1, s2, c2, w))
            types[dst] = f"i{w}" if w < 64 else "i64"
            regs[dst] = None
            continue
        m = _LL_ICMP_RE.match(line)
        if m:
            dst, pred, s1, c1, s2, c2 = m.groups()
            require_i64(s1, c1, f"icmp %{dst}")
            require_i64(s2, c2, f"icmp %{dst}")
            mit = _LL_ICMP_TYPE_RE.match(line)
            iw = int(mit.group(1)[1:]) if mit else 64
            if iw == 128:
                raise ValueError(
                    "i128 : ne tient pas dans l'IR interne 64 bits — "
                    "refus fail-closed")
            if iw < 64:
                # icmp non signé : fidèle si les opérandes sont dans
                # [0, 2^w) (induction depuis les masques d'entrée/sortie) ;
                # les constantes sont masquées à la largeur. Pour un
                # prédicat signé, le trick sext de la passe 2 a besoin du
                # bit de signe : collecté ICI (invariant V17).
                mw = (1 << iw) - 1
                const_reg(mw)
                if pred in ("slt", "sle", "sgt", "sge"):
                    const_reg(1 << (iw - 1))
                if c1 is not None:
                    c1 = int(c1) & mw
                    const_reg(c1)
                if c2 is not None:
                    c2 = int(c2) & mw
                    const_reg(c2)
            parsed.append(("icmp", dst, pred, s1, c1, s2, c2, iw))
            if c1 is not None:
                const_reg(int(c1))
            if c2 is not None:
                const_reg(int(c2))
            types[dst] = "i1"
            regs[dst] = None
            continue
        m = _LL_SELECT_RE.match(line)
        if m:
            dst, cond, s1, c1, s2, c2 = m.groups()
            if types.get(cond) != "i1":
                raise ValueError(f"select %{dst} : condition %{cond} doit être "
                                 "un i1 issu d'un icmp du même bloc")
            require_i64(s1, c1, f"select %{dst}")
            require_i64(s2, c2, f"select %{dst}")
            msv = _LL_SELECT_VALS_RE.match(line)
            iw1 = int(msv.group(1)[1:]) if msv else 64
            iw2 = int(msv.group(2)[1:]) if msv else 64
            if 128 in (iw1, iw2):
                raise ValueError(
                    "i128 : ne tient pas dans l'IR interne 64 bits — "
                    "refus fail-closed")
            for iw, sc, cc in ((iw1, s1, c1), (iw2, s2, c2)):
                if iw < 64:
                    mw = (1 << iw) - 1
                    const_reg(mw)
                    if cc is not None:
                        const_reg(int(cc) & mw)
            if iw1 < 64 and c1 is not None:
                c1 = int(c1) & ((1 << iw1) - 1)
            if iw2 < 64 and c2 is not None:
                c2 = int(c2) & ((1 << iw2) - 1)
            parsed.append(("select", dst, cond, s1, c1, s2, c2))
            if c1 is not None:
                const_reg(int(c1))
            if c2 is not None:
                const_reg(int(c2))
            if c1 is None and c2 is None and types.get(s1) == "ptr" \
                    and types.get(s2) == "ptr":
                types[dst] = "ptr"
            elif iw1 < 64 or iw2 < 64:
                types[dst] = f"i{min(iw1, iw2)}"
            else:
                types[dst] = "i64"
            regs[dst] = None
            continue
        m = _LL_GEP_RE.match(line)
        if m:
            # 0.5.3 — getelementptr = ARITHMÉTIQUE D'ADRESSES PURE. Un
            # pointeur est une BitVec 64 ; gep l'abaisse en mul/add linéaires
            # (base + Σ idx_k · sizeof(ty_k)) — aucun accès mémoire n'est
            # modélisé (load/store restent refusés). Choix DOCUMENTÉ pour
            # `inbounds` : accepté comme arithmétique pure, car le pipeline
            # ne produit que des réécritures d'équivalence — la précondition
            # inbounds du programme original est préservée par toute
            # réécriture équivalente, et Aegis n'ajoute JAMAIS d'hypothèse
            # d'inbounds lui-même (pas d'UB inventé). Fail-closed : struct
            # (layout cible/padding non modélisé), indice non-i64 (sext non
            # modélisé) et profondeur de types au-delà des scalaires/vecteurs
            # /tableaux sont REFUSÉS, jamais approximés.
            dst, _flags, rest = m.groups()
            from ll_ast import parse_type as _llty
            from ll_ast import _split_top as _llsplit
            parts = [q.strip() for q in _llsplit(rest) if q.strip()]
            if len(parts) < 2:
                raise ValueError(f"getelementptr mal formé : {line!r}")
            ty_txt = parts[0]
            # chaque opérande porte son type LLVM (<ty> <value>) : le
            # préfixe de type est dépouillé, la valeur seule est analysée.
            ops = []
            for q in parts[1:]:
                v = re.sub(r"^(?:i\d+|ptr|<[^>]*>|\[[^\]]*\]|"
                           r"\{[^}]*\})\s+", "", q)
                if v == q:
                    raise ValueError(
                        f"getelementptr %{dst} : opérande sans type "
                        f"LLVM : {q!r}")
                ops.append(v)
            base_txt, idx_txts = ops[0], ops[1:]
            mb = re.match(r"^%([\w.]+)$", base_txt)
            if not mb:
                raise ValueError(
                    f"getelementptr %{dst} : base doit être un pointeur SSA "
                    f"(ptr %reg), pas {base_txt!r}")
            bname = mb.group(1)
            if bname not in regs or types.get(bname) != "ptr":
                raise ValueError(
                    f"getelementptr %{dst} : la base %{bname} n'est pas un "
                    "pointeur connu (paramètre ptr, gep, inttoptr ou "
                    "bitcast ptr→ptr)")
            ty = _llty(ty_txt)
            scales = []
            cur = ty
            for _ in idx_txts:
                s = _ll_ty_size(cur)
                if s is None or s <= 0:
                    raise ValueError(
                        f"getelementptr %{dst} : taille de {ty_txt!r} non "
                        "déterminable sans data-layout (struct, i1, "
                        "type nommé) — refus fail-closed")
                scales.append(s)
                cur = cur.inner if cur.kind == "array" else None
            off = 0
            terms = []
            for itxt, s in zip(idx_txts, scales):
                mc = re.match(r"^(-?\d+)$", itxt)
                if mc:
                    off += int(mc.group(1)) * s
                    continue
                mr = re.match(r"^%([\w.]+)$", itxt)
                if not mr:
                    raise ValueError(
                        f"getelementptr %{dst} : indice non compris : "
                        f"{itxt!r}")
                iname = mr.group(1)
                if iname not in regs:
                    raise ValueError(
                        f"getelementptr %{dst} : indice %{iname} non défini")
                if types.get(iname) == "ptr":
                    raise ValueError(
                        f"getelementptr %{dst} : indice pointeur (%{iname}) "
                        "non supporté")
                if types.get(iname, "i64") != "i64":
                    raise ValueError(
                        f"getelementptr %{dst} : indice %{iname} de type "
                        f"{types.get(iname)} — seuls les indices i64 sont "
                        "modélisés (sext non modélisé)")
                terms.append((iname, s))
            if off:
                const_reg(off)
            for _iname, s in terms:
                if s != 1:
                    const_reg(s)
            types[dst] = "ptr"
            regs[dst] = None
            parsed.append(("gep", dst, bname, off, terms))
            continue
        raise ValueError(f"instruction LLVM hors sous-ensemble : {line!r}")

    # 0.5.6 — masquage d'ENTRÉE des paramètres i8/i16/i32 : la convention
    # de représentation est « valeur iN = zero-extend 64 bits » ; un
    # paramètre LLVM iN peut sortir de [0, 2^w) (le langage hôte ne garantit
    # rien sur les bits au-delà), donc il est masqué avant tout usage. La
    # preuve Lean 64 bits + ces masques ⟹ équivalence exacte des fonctions
    # iN sources (x mod 2^64 mod 2^w = x mod 2^w car 2^w divise 2^64).
    for pname, pidx in names.items():
        pt = types.get(pname)
        if pt in ("i8", "i16", "i32"):
            pmw = (1 << int(pt[1:])) - 1
            prog.append(("and", pidx, const_reg(pmw), 0, 0))
            regs[pname] = n_inputs + len(consts) + len(prog) - 1

    for entry in parsed:
        kind, dst = entry[0], entry[1]
        if kind == "bin":
            _, _, op, s1, c1, s2, c2, w = entry
            r1 = reg_or_const(s1, c1)
            ir_op = _LL_MAP[op]
            if ir_op in SHIFTS:
                amt = int(c2)
                if w < 64 and op == "ashr":
                    # 0.5.7 — ashr iN fidèle : ashr interprète la valeur
                    # w bits comme SIGNÉE. Extension de signe d'abord
                    # (trick sext : and masque ; xor bit de signe ; sub
                    # bit de signe), ashr 64 bits ensuite, puis masque de
                    # sortie — le motif w bits du résultat est exactement
                    # ashr_w(x, amt), et la valeur reste dans [0, 2^w).
                    mw = (1 << w) - 1
                    sign_bit = 1 << (w - 1)
                    prog.append(("and", r1, const_reg(mw), 0, 0))
                    r_m = n_inputs + len(consts) + len(prog) - 1
                    prog.append(("xor", r_m, const_reg(sign_bit), 0, 0))
                    r_f = n_inputs + len(consts) + len(prog) - 1
                    prog.append(("sub", r_f, const_reg(sign_bit), 0, 0))
                    r_sx = n_inputs + len(consts) + len(prog) - 1
                    prog.append(("ashr", r_sx, const_reg(amt), 0, amt))
                else:
                    prog.append((ir_op, r1, const_reg(amt), 0, amt))
            else:
                r2 = reg_or_const(s2, c2)
                prog.append((ir_op, r1, r2, 0, 0))
            if w < 64 and ir_op in ("add", "sub", "mul", "shl", "ashr"):
                # Résultat hors [0, 2^w) : masque de SORTIE fidèle. Les
                # autres ops (and/or/xor, lshr, udiv/urem) sont fermées
                # sur [0, 2^w) dès lors que les opérandes le sont.
                r_last = n_inputs + len(consts) + len(prog) - 1
                prog.append(("and", r_last, const_reg((1 << w) - 1), 0, 0))
        elif kind == "icmp":
            _, _, pred, s1, c1, s2, c2, iw = entry
            r1 = reg_or_const(s1, c1)
            r2 = reg_or_const(s2, c2)
            if iw < 64 and pred in ("slt", "sle", "sgt", "sge"):
                # 0.5.7 — icmp signé iN fidèle : la comparaison signée
                # w bits ≡ comparaison signée 64 bits des EXTENSIONS de
                # signe (sext préserve l'ordre signed). Trick sext sur
                # chaque opérande — les valeurs restent dans l'invariant
                # « iN = zero-extend » après le masque inclus dans le
                # trick, et icmpslt lit des 64 bits signés exacts.
                sext_regs = []
                for r_op in (r1, r2):
                    mw = (1 << iw) - 1
                    sign_bit = 1 << (iw - 1)
                    prog.append(("and", r_op, const_reg(mw), 0, 0))
                    r_m = n_inputs + len(consts) + len(prog) - 1
                    prog.append(("xor", r_m, const_reg(sign_bit), 0, 0))
                    r_f = n_inputs + len(consts) + len(prog) - 1
                    prog.append(("sub", r_f, const_reg(sign_bit), 0, 0))
                    sext_regs.append(
                        n_inputs + len(consts) + len(prog) - 1)
                r1, r2 = sext_regs
            # 0.5.4 — TOUS les prédicats icmp LLVM sont abaissés sur les
            # trois opérations IR (icmpeq/icmpult/icmpslt) : permutation
            # des opérandes pour les prédicats inversés, xor 1 pour les
            # négations (le résultat icmp est exactement 0/1). Aucun
            # oracle modifié ; le coût IR supérieur est rattrapable par
            # l'egraph. Avant : KeyError sur ne/ugt/sgt/… (code réel
            # `if (x != y)` rejeté).
            base, inv = _LL_ICMP_DECOMP[pred]
            if base == "eq":
                prog.append(("icmpeq", r1, r2, 0, 0))
            elif base == "ult":
                prog.append(("icmpult", r1, r2, 0, 0))
            elif base == "ult_r":
                prog.append(("icmpult", r2, r1, 0, 0))
            elif base == "slt":
                prog.append(("icmpslt", r1, r2, 0, 0))
            else:  # slt_r
                prog.append(("icmpslt", r2, r1, 0, 0))
            if inv:
                r_last = n_inputs + len(consts) + len(prog) - 1
                prog.append(("xor", r_last, const_reg(1), 0, 0))
        elif kind == "conv":
            _, _, op, s1, _c, src_w = entry
            r1 = regs[s1]
            if op == "bitcast" or src_w is None or src_w == 64:
                # Alias gratuit (bitcast, ou source déjà 64 bits).
                regs[dst] = r1
                continue
            m_src = (1 << src_w) - 1
            if op in ("zext", "trunc"):
                prog.append(("and", r1, const_reg(m_src), 0, 0))
            else:  # sext : extension de signe arithmétique
                sign_bit = 1 << (src_w - 1)
                prog.append(("and", r1, const_reg(m_src), 0, 0))
                r_masked = n_inputs + len(consts) + len(prog) - 1
                prog.append(("xor", r_masked, const_reg(sign_bit), 0, 0))
                r_flipped = n_inputs + len(consts) + len(prog) - 1
                prog.append(("sub", r_flipped, const_reg(sign_bit), 0, 0))
            regs[dst] = n_inputs + len(consts) + len(prog) - 1
            continue
        elif kind == "falias":
            _, dst, s1 = entry
            r1 = regs.get(s1)
            if r1 is None:
                raise ValueError(f"freeze %{dst} : registre %{s1} inconnu")
            regs[dst] = r1
            continue
        elif kind == "palias":
            _, dst, s1 = entry
            r1 = regs.get(s1)
            if r1 is None:
                raise ValueError(
                    f"conversion vers %{dst} : registre %{s1} inconnu")
            regs[dst] = r1
            continue
        elif kind == "gep":
            _, dst, bname, off, terms = entry
            r = regs.get(bname)
            if r is None:
                raise ValueError(
                    f"getelementptr %{dst} : base %{bname} non définie "
                    "avant usage")
            if off:
                prog.append(("add", r, const_reg(off), 0, 0))
                r = n_inputs + len(consts) + len(prog) - 1
            for iname, s in terms:
                ri = regs.get(iname)
                if ri is None:
                    raise ValueError(
                        f"getelementptr %{dst} : indice %{iname} non défini "
                        "avant usage")
                if s != 1:
                    prog.append(("mul", ri, const_reg(s), 0, 0))
                    rt = n_inputs + len(consts) + len(prog) - 1
                else:
                    rt = ri
                prog.append(("add", r, rt, 0, 0))
                r = n_inputs + len(consts) + len(prog) - 1
            regs[dst] = r
            continue
        else:
            _, _, cond, s1, c1, s2, c2 = entry
            rc = regs[cond]
            r1 = reg_or_const(s1, c1)
            r2 = reg_or_const(s2, c2)
            prog.append((SELECT, rc, r1, r2, 0))
        regs[dst] = n_inputs + len(consts) + len(prog) - 1

    if ret_operand is None:
        raise ValueError("aucun `ret i64` trouvé dans la fonction LLVM")
    rname, rconst = ret_operand
    if rconst is not None:
        raise ValueError("`ret i64 <constante>` non supporté (l'IR exige "
                         "au moins une instruction)")
    if rname not in regs:
        raise ValueError(f"ret vers un registre inconnu : %{rname}")
    if types.get(rname) == "i128":
        raise ValueError(
            "ret i128 : ne tient pas dans l'IR interne 64 bits — "
            "refus fail-closed")
    if types.get(rname) not in ("i8", "i16", "i32", "i64") \
            and not (isinstance(types.get(rname), str)
                     and types[rname].startswith("<")):
        raise ValueError(f"ret vers %{rname} de type {types.get(rname)} : refus")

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
    kept_idx = [i for i, k in enumerate(keep) if k]
    kept = [prog[i] for i in kept_idx]
    if not kept:
        raise ValueError("aucune instruction i64 exploitable dans le .ll")
    # Le DCE retire des instructions mortes : les refs pointaient les
    # positions D'ORIGINE (dst = n_base + position). Sans compactage, un
    # trou intermédiaire laisse des refs >= n_base + nouvelle position —
    # validate_regs refuserait tout bloc porteur de code mort. On remappe
    # r1/r2/r3 (jamais imm : un immédiat peut coïncider avec un indice).
    mapping = {n_base + i: n_base + j for j, i in enumerate(kept_idx)}
    kept = [(inst[0], mapping.get(inst[1], inst[1]),
             mapping.get(inst[2], inst[2]), mapping.get(inst[3], inst[3]),
             inst[4]) for inst in kept]
    return kept, consts, n_inputs, cfg


# ── Scanner multi-blocs (fichiers COMPLETS) ─────────────────────────────────

_LL_LABEL_RE = re.compile(r"^[\w.$-]+:\s*(;.*)?$")
_LL_BREAK_RE = re.compile(
    r"^(br\b|switch\b|indirectbr\b|invoke\b|callbr\b|resume\b|unreachable\b)")
_LL_ANY_DEF_RE = re.compile(r"^%([\w.]+)\s*=")


def _ll_func_bodies(text):
    """(name, params_str, body, ob) par fonction define i64 (accolade
    fermante détectée par regex multiligne — indentation tolérée, V17).
    V23 : retourne en plus ob, l'offset absolu de l'accolade ouvrante
    (le corps commence à ob + 1) pour le suivi des spans de réécriture."""
    out = []
    for m in _LL_DEFINE_RE.finditer(text):
        ob = text.index("{", m.start())
        cb = _ll_close_brace(text, ob)
        if cb < 0:
            continue
        out.append((m.group(1), m.group(2), text[ob + 1:cb], ob))
    return out


def _ll_supported(line):
    return bool(_LL_INST_RE.match(line) or _LL_ICMP_RE.match(line)
                or _LL_SELECT_RE.match(line) or _LL_CONV_RE.match(line)
                or _LL_FREEZE_RE.match(line))


_LL_BIN_TYPE_RE = re.compile(
    r"^\s*%[\w.]+\s*=\s*(?:add|sub|mul|xor|and|or|shl|lshr|ashr|udiv|urem)\s+"
    r"(?:(?:nuw|nsw|exact|disjoint)\s+)*(i\d+)\s")
_LL_ICMP_TYPE_RE = re.compile(
    r"^\s*%[\w.]+\s*=\s*icmp\s+\w+\s+(i\d+)\s")
_LL_SELECT_VALS_RE = re.compile(
    r"^\s*%[\w.]+\s*=\s*select\s+i1\s+%[\w.]+\s*,\s*(i\d+)\s+"
    r"(?:%[\w.]+|-?\d+)\s*,\s*(i\d+)\s+(?:%[\w.]+|-?\d+)\s*$")


def ll_narrow_types(line):
    """Types scalaires iN des opérandes de valeur d'une instruction
    bin/icmp/select — [] si non applicable (ret, conv, gep, br...)."""
    m = _LL_BIN_TYPE_RE.match(line)
    if m:
        return [m.group(1)]
    m = _LL_ICMP_TYPE_RE.match(line)
    if m:
        return [m.group(1)]
    m = _LL_SELECT_VALS_RE.match(line)
    if m:
        return [m.group(1), m.group(2)]
    return []


def ll_unfaithful_reason(text):
    """Raison de refus fail-closed si le corps contient une opération
    scalaire iN qui n'est PAS abaissée fidèlement : i128 seulement
    (ne tient pas dans l'IR interne 64 bits — refus permanent).
    Depuis 0.5.7, TOUT i8/i16/i32 est fidèlement abaissé : ops fermées,
    masques d'entrée/sortie, ashr par extension de signe (trick sext +
    ashr 64 bits + masque) et icmp signé par sext des deux opérandes.
    None si tout est modélisé."""
    for ln in text.splitlines():
        ln = ln.split(";")[0].strip()
        for t in ll_narrow_types(ln):
            if t == "i128":
                return ("i128 : ne tient pas dans l'IR interne 64 bits — "
                        "refus fail-closed")
    return None


def _ll_line_uses(line):
    """Noms SSA utilisés (opérandes) — hors destination."""
    rhs = line.split("=", 1)[1] if "=" in line else line
    return re.findall(r"%([\w.]+)", rhs)


def _rename_ll_uses(line, names):
    if "=" not in line:
        return line
    lhs, rhs = line.split("=", 1)
    return lhs + "=" + re.sub(
        r"%([\w.]+)",
        lambda match: "%" + names.get(match.group(1), match.group(1)),
        rhs)


def scan_ll_blocks(text, upstream=True):
    """Découpe un .ll COMPLET en blocs purs certifiables. Retourne
    (blocks, skipped). Chaque bloc : mini-fonction reconstruite et repassée
    dans parse_ll (validation intégrale réutilisée). Les variables libres
    (≤ 2, typées i64) deviennent les paramètres p0/p1 du bloc.

    V23 : chaque bloc porte en plus "spans" — les offsets ABSOLUS
    (début, fin) de chaque ligne du segment dans le texte source (sans le
    retour à la ligne) — et "defs" (noms SSA définis dans le segment).
    Ces métadonnées alimentent la réécriture in-place fail-closed
    (--rewrite-ir) ; elles restent sans effet pour les usages existants.

    0.6.4 : `upstream=True` active la levée fail-closed des loads noalias
    en lecture seule. Le load reste dans le source ; son type permet seulement
    de typer une entrée fraîche du bloc pur en aval. `AEGIS_UPSTREAM=0`
    désactive ce comportement.
    """
    blocks, skipped = [], []
    lifted_loads = {}
    lifted_aliases = {}
    if upstream:
        import os as _os
        if _os.environ.get("AEGIS_UPSTREAM", "1") != "0":
            try:
                from upstream import noalias_readonly_load_plan
                lifted_loads, lifted_aliases = noalias_readonly_load_plan(text)
            except Exception:
                lifted_loads = {}
                lifted_aliases = {}
    for fname, params, body, ob in _ll_func_bodies(text):
        gtypes = {}
        for p in params.split(","):
            mp = _LL_PARAM_RE.match(p.strip())
            if mp:
                tm = re.search(r"(i(?:8|16|32|64|128)|<[^>]+>)", p)
                gtypes[mp.group(1)] = tm.group(1) if tm else "i64"
        lifted_types = lifted_loads.get(fname, {})
        gtypes.update(lifted_types)
        seg = []
        seg_defs = {}
        current_label = "entry"

        def flush(ret_name=None):
            nonlocal seg, seg_defs
            lines, defs = seg, seg_defs
            seg, seg_defs = [], {}
            if not lines:
                return
            block_aliases = lifted_aliases.get(fname, {}).get(
                current_label, {})
            if block_aliases:
                lines = [(_rename_ll_uses(ln, block_aliases), s, e)
                         for ln, s, e in lines]
                ret_name = block_aliases.get(ret_name, ret_name)
            narrow = ll_unfaithful_reason(
                "\n".join(ln for ln, _s, _e in lines))
            if narrow:
                skipped.append({"func": fname, "reason": narrow})
                return
            target = None
            if ret_name and ret_name in defs:
                typ = defs[ret_name]
                if typ in ("i8", "i16", "i32", "i64", "i128") \
                        or typ.startswith("<"):
                    target = ret_name
            if target is None:
                integer_defs = [
                    d for d, typ in defs.items()
                    if typ in ("i8", "i16", "i32", "i64", "i128")
                    or typ.startswith("<")
                ]
                if not integer_defs:
                    skipped.append({"func": fname,
                                    "reason": "segment sans valeur entière"})
                    return
                target = integer_defs[-1]
            free = []
            for ln, _s, _e in lines:
                for u in _ll_line_uses(ln):
                    if u not in defs and u not in free:
                        free.append(u)
            if ret_name and ret_name not in defs and ret_name not in free:
                free.append(ret_name)
            if any(gtypes.get(u) not in (
                    "i8", "i16", "i32", "i64", "i128")
                    and not (isinstance(gtypes.get(u), str)
                             and gtypes[u].startswith("<"))
                    for u in free):
                skipped.append({"func": fname,
                                "reason": "variable libre non-entière ou inconnue"})
                return
            if not 1 <= len(free) <= 6:
                skipped.append({"func": fname,
                                "reason": f"{len(free)} variables libres "
                                          "(1 à 6 supportées)"})
                return
            rename = {u: f"p{i}" for i, u in enumerate(free)}

            def ren(ln):
                return re.sub(r"%([\w.]+)",
                              lambda m: "%" + rename.get(m.group(1), m.group(1)),
                              ln)
            ps = ", ".join(
                f"{gtypes.get(u, 'i64')} %{rename[u]}" for u in free)
            target_type = defs.get(target, "i64")
            mini = (f"define {target_type} @blk({ps}) {{\n"
                    + "\n".join(ren(ln) for ln, _s, _e in lines)
                    + f"\nret {target_type} %{rename.get(target, target)}\n}}\n")
            try:
                prog, consts, n = parse_ll(mini)
            except ValueError as e:
                skipped.append({"func": fname, "reason": str(e)[:160]})
                return
            block = {"func": fname, "index": len(
                [b for b in blocks if b["func"] == fname]),
                "prog": prog, "consts": consts, "n_inputs": n,
                "inputs": free, "value": target,
                "spans": [(s, e) for _ln, s, e in lines],
                "defs": list(defs)}
            lifted_free = [u for u in free if u in lifted_types]
            if lifted_free:
                block["memory_lifted"] = lifted_free
            blocks.append(block)

        # V23 : parcours avec offsets absolus. body commence à ob + 1 ;
        # split("\n") conserve les \r éventuels (CRLF) dans raw : le span
        # s'arrête AVANT le \r afin de préserver les fins de ligne.
        abs_pos = ob + 1
        for raw in body.split("\n"):
            abs_start = abs_pos
            abs_pos += len(raw) + 1
            span_end = abs_start + len(raw) \
                - (1 if raw.endswith("\r") else 0)
            line = raw.split(";")[0].strip()
            if not line:
                continue
            label_match = _LL_LABEL_RE.match(line)
            if label_match:
                flush()
                current_label = line.split(":", 1)[0].strip()
                continue
            if _LL_BREAK_RE.match(line):
                flush()
                continue
            mret = _LL_RET_RE.match(line)
            if mret:
                flush(ret_name=mret.group(1))
                continue
            if any(bad in line for bad in _LL_FORBIDDEN) or not _ll_supported(line):
                flush()
                continue
            if text[abs_start:span_end] != raw[:-1 if raw.endswith("\r") else None]:
                flush()  # incohérence d'offset : fail-closed, bloc ignoré
                continue
            dst = _LL_ANY_DEF_RE.match(line).group(1)
            if _LL_ICMP_RE.match(line):
                typ = "i1"
            elif _LL_CONV_RE.match(line):
                tm = re.search(r"\bto\s+(i(?:8|16|32|64|128)|<[^>]+>)",
                               line)
                typ = tm.group(1) if tm else "i64"
            elif _LL_FREEZE_RE.match(line):
                tm = re.search(r"\bfreeze\s+(i(?:8|16|32|64|128)|<[^>]+>)",
                               line)
                typ = tm.group(1) if tm else "i64"
            else:
                tm = re.search(r"\b(add|sub|mul|xor|and|or|shl|lshr|ashr|udiv|urem)"
                               r"\s+(?:(?:nuw|nsw|exact|disjoint)\s+)*"
                               r"(i(?:8|16|32|64|128)|<[^>]+>)",
                               line)
                typ = tm.group(2) if tm else "i64"
            seg.append((line, abs_start, span_end))
            seg_defs[dst] = typ
            gtypes[dst] = typ
        flush()
    return blocks, skipped


def _wat_func_spans(text):
    """Spans (start, end) de chaque (func ...) — parenthésage conscient des
    chaînes entre guillemets."""
    spans = []
    i = 0
    while True:
        j = text.find("(func", i)
        if j < 0:
            break
        if j + 5 < len(text) and text[j + 5] not in " \t\n\r(":
            i = j + 5
            continue
        depth, k, in_str = 0, j, False
        while k < len(text):
            ch = text[k]
            if in_str:
                if ch == "\\":
                    k += 1
                elif ch == '"':
                    in_str = False
            else:
                if ch == '"':
                    in_str = True
                elif ch == "(":
                    depth += 1
                elif ch == ")":
                    depth -= 1
                    if depth == 0:
                        spans.append((j, k + 1))
                        break
            k += 1
        else:
            raise ValueError("fonction .wat non fermée")
        i = k + 1
    return spans


def scan_wat_blocks(text):
    """Découpe un module .wat COMPLET : chaque fonction folded pure est
    repassée dans parse_wat (module à fonction unique reconstruit)."""
    blocks, skipped = [], []
    for idx, (a, b) in enumerate(_wat_func_spans(text)):
        frag = text[a:b]
        try:
            prog, consts, n = parse_wat(f"(module {frag})")
        except ValueError as e:
            skipped.append({"func": f"func{idx}", "reason": str(e)[:160]})
            continue
        blocks.append({"func": f"func{idx}", "index": 0, "prog": prog,
                       "consts": consts, "n_inputs": n,
                       "inputs": [f"local{i}" for i in range(n)],
                       "value": "result"})
    if not blocks and not skipped:
        skipped.append({"func": "?", "reason": "aucune fonction .wat trouvée"})
    return blocks, skipped


def scan_blocks(text, kind):
    if kind == "ll":
        return scan_ll_blocks(text)
    if kind == "wat":
        return scan_wat_blocks(text)
    raise ValueError(f"kind inconnu : {kind!r} (attendu 'll' ou 'wat')")


def scan_file(path):
    """Dispatcher par extension (.ll / .wat). Retourne (blocks, skipped)."""
    low = path.lower()
    if low.endswith(".ll"):
        kind = "ll"
    elif low.endswith(".wat"):
        kind = "wat"
    else:
        raise ValueError("extension attendue : .ll ou .wat")
    with open(path, encoding="utf-8") as f:
        return scan_blocks(f.read(), kind)
