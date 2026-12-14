"""0.4.5 roadmap 1 — parseur AST LLVM IR complet en Python pur.

Parseur récursif descendant (tokenizer + AST) pour le format texte LLVM IR
émis par `clang -S -emit-llvm` et `rustc --emit=llvm-ir` : types imbriqués
(structures { i64, ptr }, vecteurs <N x i8>, tableaux [N x ty], pointeurs
opaques ptr), phi multi-branches, appels, getelementptr complexes,
métadonnées et attributs — zéro dépendance (stdlib seule).

Rôle : segmentation FIABLE des DAGs purs (l'AST connaît le type de CHAQUE
définition SSA, y compris hors bloc d'entrée — les regex du scanner
historique n'en tirent que les paramètres). Fail-soft : tout échec de
parse laisse l'appelant retomber sur le scanner regex existant.

Aucune sémantique n'est décidée ici : les segments extraits repassent dans
`frontend.parse_ll` (validation intégrale) puis dans les oracles du
pipeline — le parseur est un GÉNÉRATEUR de candidats de découpage, jamais
un juge.
"""
import re


# ── Tokenizer ────────────────────────────────────────────────────────────────

_TOK_RE = re.compile(r"""
      (?P<ws>\s+)
    | (?P<comment>;[^\n]*)
    | (?P<cmt_block>![^\s,=\[\]{}()<>]*)
    | (?P<local>%[-\w.$]+)
    | (?P<global>@[-\w.$]+)
    | (?P<attr>\#[\w.$]+)
    | (?P<meta>![\w.$]+)
    | (?P<str>"(?:[^"\\]|\\.)*")
    | (?P<cstr>c"[^"]*")
    | (?P<num>-?\d+(?:\.\d+)?(?:e[+-]?\d+)?)
    | (?P<hex>[+-]?0x[0-9a-fA-F]+)
    | (?P<id>[A-Za-z_][A-Za-z0-9_.]*)
    | (?P<punct><<|>>|[{}()\[\]<>,=*:|])
""", re.VERBOSE)

KEYWORDS = {"define", "declare", "target", "source_filename", "attributes",
            "type", "global", "metadata"}


def tokenize(text):
    """Liste de (kind, value, line) ; kinds : local/global/attr/meta/str/
    cstr/num/hex/id/punct. Les commentaires et espaces sont omis."""
    toks = []
    line = 1
    pos = 0
    n = len(text)
    while pos < n:
        m = _TOK_RE.match(text, pos)
        if not m:
            # caractère inconnu (étiquette ':', '=', …) — token ponctuation
            ch = text[pos]
            if ch in "=:":
                toks.append(("punct", ch, line))
                pos += 1
                if ch == "\n":
                    line += 1
                continue
            if ch == "\n":
                line += 1
                pos += 1
                continue
            raise ValueError(f"caractère LLVM inattendu {ch!r} "
                             f"(ligne {line})")
        kind = m.lastgroup
        val = m.group()
        pos = m.end()
        if kind in ("ws", "comment"):
            line += val.count("\n")
            continue
        if kind == "cmt_block":
            continue
        toks.append((kind, val, line))
    return toks


# ── Types ────────────────────────────────────────────────────────────────────

class Ty:
    __slots__ = ("kind", "size", "inner", "name")

    def __init__(self, kind, size=None, inner=None, name=None):
        self.kind = kind
        self.size = size
        self.inner = inner
        self.name = name

    def __repr__(self):
        if self.kind == "int":
            return f"i{self.size}"
        if self.kind == "vec":
            return f"<{self.size} x {self.inner!r}>"
        if self.kind == "array":
            return f"[{self.size} x {self.inner!r}]"
        if self.kind == "struct":
            return "{" + ", ".join(map(repr, self.inner)) + "}"
        return self.kind

    @property
    def scalar_bits(self):
        """Largeur scalaire (bits) d'un type entier ou vecteur d'entiers."""
        if self.kind == "int":
            return self.size
        if self.kind == "vec" and self.inner is not None:
            return self.inner.scalar_bits
        return None

    @property
    def is_integer_like(self):
        return self.scalar_bits is not None


_INT_TY = re.compile(r"^i(\d+)$")
_VEC_TY = re.compile(r"^<\s*(\d+)\s+x\s+(.+?)\s*>$")


def parse_type(text):
    """Type LLVM depuis une chaîne (types simples, vecteurs, tableaux,
    structures littérales). Lève ValueError si non déterminable."""
    t = text.strip()
    m = _INT_TY.match(t)
    if m:
        return Ty("int", size=int(m.group(1)))
    if t in ("ptr", "token", "label", "void"):
        return Ty(t)
    m = _VEC_TY.match(t)
    if m:
        return Ty("vec", size=int(m.group(1)),
                  inner=parse_type(m.group(2)))
    if t.startswith("["):
        m = re.match(r"^\[\s*(\d+)\s*x\s+(.+)\]$", t)
        if m:
            return Ty("array", size=int(m.group(1)),
                      inner=parse_type(m.group(2)))
        raise ValueError(f"type tableau non supporté : {t!r}")
    if t.startswith("{") and t.endswith("}"):
        parts = _split_top(t[1:-1])
        return Ty("struct", inner=[parse_type(p) for p in parts])
    if t.startswith("%"):
        return Ty("named", name=t)
    if t in ("float", "double", "half", "fp128"):
        return Ty(t)
    raise ValueError(f"type LLVM non supporté : {t!r}")


def _split_top(s):
    """Split par ',' au niveau supérieur (crochets/ accolades imbriquées)."""
    parts, depth, cur = [], 0, []
    for ch in s:
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth -= 1
        if ch == "," and depth == 0:
            parts.append("".join(cur))
            cur = []
        else:
            cur.append(ch)
    if cur:
        parts.append("".join(cur))
    return [p.strip() for p in parts if p.strip()]


# ── AST ──────────────────────────────────────────────────────────────────────

class Inst:
    __slots__ = ("op", "dst", "type", "flags", "ops", "extra", "text",
                 "line_first", "line_last")

    def __init__(self, op, dst, type_, flags, ops, extra=None, text=""):
        self.op = op
        self.dst = dst
        self.type = type_
        self.flags = flags or []
        self.ops = ops
        self.extra = extra
        self.text = text
        self.line_first = None
        self.line_last = None


class Block:
    __slots__ = ("label", "insts")

    def __init__(self, label):
        self.label = label
        self.insts = []


class Func:
    __slots__ = ("name", "ret_type", "params", "blocks",
                 "line_first", "line_last", "noalias_params")

    def __init__(self, name, ret_type, params, noalias_params=None):
        self.name = name
        self.ret_type = ret_type
        self.params = params
        self.blocks = []
        self.line_first = None
        self.line_last = None
        # 0.4.9 : noms des paramètres porteurs de l'attribut `noalias`
        # (émis par rustc pour toutes les références &mut). Vide par
        # défaut — l'absence d'information reste conservative.
        self.noalias_params = noalias_params or frozenset()

    def def_types(self):
        """{nom SSA: Ty} pour TOUTES les définitions de la fonction."""
        out = {}
        for name, ty in self.params:
            out[name] = ty
        for b in self.blocks:
            for i in b.insts:
                if i.dst:
                    out[i.dst] = i.type
        return out

    def param_types(self):
        return dict(self.params)


class Module:
    __slots__ = ("functions", "declares")

    def __init__(self):
        self.functions = []
        self.declares = []


PURE_OPS = {"add", "sub", "mul", "shl", "lshr", "ashr", "and", "or", "xor",
            "icmp", "select", "zext", "sext", "trunc", "freeze"}
BARRIER_OPS = {"call", "load", "store", "getelementptr", "alloca", "phi",
               "atomicrmw", "cmpxchg", "fence", "va_arg", "landingpad"}
TERM_OPS = {"ret", "br", "switch", "invoke", "unreachable", "indirectbr",
            "callbr", "resume"}


# ── Parseur ──────────────────────────────────────────────────────────────────

_LINE_SPLIT = None


class _Lines:
    r"""Vue par lignes de tokens : le format texte LLVM est orienté ligne.
    spans[i] = (première, dernière) ligne PHYSIQUE de la ligne logique i
    (les instructions à continuation `\` fusionnent plusieurs lignes)."""

    def __init__(self, toks):
        self.lines = []
        self.spans = []
        cur = []
        first = None
        last = None
        for kind, val, line in toks:
            if len(self.lines) + 1 < line:
                if cur:
                    self.lines.append(cur)
                    self.spans.append((first, last))
                while len(self.lines) + 1 < line:
                    self.lines.append([])
                    self.spans.append(None)
                cur = []
                first = None
            if first is None:
                first = line
            last = line
            cur.append((kind, val))
        if cur:
            self.lines.append(cur)
            self.spans.append((first, last))

    def __getitem__(self, i):
        return self.lines[i]

    def __len__(self):
        return len(self.lines)


class Parser:
    def __init__(self, text):
        self.lines = _Lines(tokenize(text))
        self.module = Module()

    def parse(self):
        i = 0
        n = len(self.lines)
        while i < n:
            ln = self.lines[i]
            if not ln:
                i += 1
                continue
            head = ln[0][1]
            if head == "define":
                i = self._parse_function(i)
            elif head == "declare":
                self.module.declares.append(
                    " ".join(v for _k, v in ln))
                i += 1
            else:
                i += 1
        return self.module

    # -- helpers --
    @staticmethod
    def _text(ln, start=0):
        # les métadonnées (!dbg, !7, …) sont retirées par le tokenizer :
        # la jointure laisse alors une virgule finale parasite.
        return " ".join(v for _k, v in ln[start:]).rstrip(" ,")

    @staticmethod
    def _parse_params(text):
        """Paramètres d'un define : type [attrs]* [%nom]? — le type est
        déterminé par le plus court préfixe de tokens accepté par
        parse_type ; les attributs (noundef, align 8, byval(%t), …) et le
        nom SSA optionnel sont ignorés sémantiquement."""
        params = []
        for p in _split_top(text):
            p = p.strip()
            if not p:
                continue
            toks = p.split()
            ty = None
            k = 0
            for k in range(1, len(toks) + 1):
                try:
                    ty = parse_type(" ".join(toks[:k]))
                    break
                except ValueError:
                    continue
            if ty is None:
                raise ValueError(f"paramètre non compris : {p!r}")
            rest = toks[k:]
            pname = None
            if rest and rest[-1].startswith("%"):
                pname = rest[-1][1:]
            params.append((pname, ty))
        return params

    @staticmethod
    def _noalias_names(text):
        """Noms des paramètres porteurs de `noalias` dans la liste de
        paramètres d'un define. Seuls les tokens `%nom` nus comptent —
        les groupes d'attributs (`byval(%t)`, …) ne commencent pas par `%`."""
        out = set()
        for p in _split_top(text):
            toks = p.split()
            if "noalias" in toks:
                for t in toks:
                    if t.startswith("%"):
                        out.add(t[1:])
        return frozenset(out)

    def _parse_function(self, i):
        ln = self.lines[i]
        txt = self._text(ln)
        # define [attrs] <ret-ty> @name(<params>) [fn-attrs] {
        m = re.match(
            r"define\s+(?:(?:\w+\s+)*?)((?:i\d+|ptr|void|float|double|half|"
            r"fp128|<[^(]*>|%[\w.$]+|\[[^\]]*\]|\{[^}]*\}))\s*"
            r"@([\w.$-]+)\s*\(([^)]*)\)[^{]*\{", txt)
        if not m:
            raise ValueError(f"en-tête define non compris : {txt[:120]!r}")
        ret_ty = parse_type(m.group(1))
        name = m.group(2)
        params = self._parse_params(m.group(3))
        func = Func(name, ret_ty, params,
                    noalias_params=self._noalias_names(m.group(3)))
        self.module.functions.append(func)
        span = self.lines.spans[i] if i < len(self.lines.spans) else None
        if span:
            func.line_first = span[0]
        i += 1
        cur = Block("entry")
        while i < len(self.lines):
            ln = self.lines[i]
            if not ln:
                i += 1
                continue
            first_kind, first_val = ln[0]
            if first_val == "define":
                break
            if first_val == "}":
                span = self.lines.spans[i] if i < len(self.lines.spans) \
                    else None
                if span:
                    func.line_last = span[0]
                func.blocks.append(cur)
                return i + 1
            # label : "name:", "3:" ou "\"quoted label:\"" (+ preds en
            # commentaire, déjà retirés par le tokenizer)
            if (first_kind in ("id", "num", "str") and len(ln) >= 2
                    and ln[1][1] == ":"):
                func.blocks.append(cur)
                cur = Block(first_val)
                i += 1
                continue
            try:
                inst = self._parse_inst(ln)
            except ValueError:
                inst = None
            if inst is not None:
                span = self.lines.spans[i] if i < len(self.lines.spans) \
                    else None
                if span:
                    inst.line_first, inst.line_last = span
                cur.insts.append(inst)
            i += 1
        func.blocks.append(cur)
        return i

    def _parse_inst(self, ln):
        txt = self._text(ln)
        kinds = [k for k, _v in ln]
        vals = [v for _k, v in ln]
        # affectation : %dst = ...
        dst = None
        start = 0
        if kinds and kinds[0] == "local" and len(ln) >= 2 and ln[1][1] == "=":
            dst = vals[0][1:]
            start = 2
        if start >= len(vals):
            return None
        kw = vals[start]
        rest = vals[start + 1:]
        rest_txt = " ".join(rest)
        if kw in TERM_OPS:
            return Inst(kw, dst, Ty("void"), [], [rest_txt], text=txt)
        if kw in BARRIER_OPS or kw in ("fence",):
            return self._parse_barrier(kw, dst, rest_txt, txt)
        if kw in ("add", "sub", "mul", "shl", "lshr", "ashr", "and", "or",
                  "xor", "udiv", "urem", "sdiv", "srem", "fadd", "fsub",
                  "fmul", "fdiv"):
            return self._parse_binary(kw, dst, rest_txt, txt)
        if kw == "icmp":
            return self._parse_icmp(dst, rest_txt, txt)
        if kw == "select":
            return self._parse_select(dst, rest_txt, txt)
        if kw in ("zext", "sext", "trunc", "fptrunc", "fpext", "fptoui",
                  "fptosi", "uitofp", "sitofp", "ptrtoint", "inttoptr",
                  "bitcast", "addrspacecast"):
            return self._parse_conv(kw, dst, rest_txt, txt)
        if kw == "freeze":
            ty, op = self._split_ty_op(rest_txt)
            return Inst("freeze", dst, ty, [], [op], text=txt)
        if kw == "extractvalue" or kw == "insertvalue":
            return Inst(kw, dst, Ty("unknown"), [], [rest_txt], text=txt)
        # instruction non reconnue : conservée comme barrière générique
        return Inst("other", dst, Ty("unknown"), [], [rest_txt], text=txt)

    @staticmethod
    def _split_ty_op(rest):
        """(<ty> <operand>) — le type peut contenir des espaces."""
        depth = 0
        for idx, ch in enumerate(rest):
            if ch in "<[{":
                depth += 1
            elif ch in ">]}":
                depth -= 1
            elif ch == " " and depth == 0:
                return parse_type(rest[:idx]), rest[idx + 1:].strip()
        raise ValueError(f"type/opérande non séparables : {rest!r}")

    def _parse_binary(self, kw, dst, rest, txt):
        flags = []
        toks = rest.split()
        j = 0
        while j < len(toks) and toks[j] in ("nuw", "nsw", "exact",
                                            "disjoint", "fast",
                                            "nnan", "ninf", "nsz",
                                            "arcp", "contract",
                                            "afn", "reassoc"):
            flags.append(toks[j])
            j += 1
        rest2 = " ".join(toks[j:])
        ty, ops = self._split_ty_op(rest2)
        op_list = [o.strip() for o in _split_top(ops)]
        return Inst(kw, dst, ty, flags, op_list, text=txt)

    def _parse_icmp(self, dst, rest, txt):
        flags = []
        if rest.startswith("samesign "):
            flags.append("samesign")
            rest = rest[len("samesign "):].strip()
        toks = rest.split(None, 1)
        if not toks:
            raise ValueError(f"icmp mal formé : {txt!r}")
        pred = toks[0]
        rest2 = toks[1] if len(toks) > 1 else ""
        ty, ops = self._split_ty_op(rest2)
        return Inst("icmp", dst, Ty("int", size=1), flags, [pred] +
                    [o.strip() for o in _split_top(ops)], text=txt)

    def _parse_select(self, dst, rest, txt):
        parts = _split_top(rest)
        if len(parts) != 3:
            raise ValueError(f"select mal formé : {txt!r}")
        ct, cop = self._split_ty_op(parts[0])
        at, aop = self._split_ty_op(parts[1])
        _bt, bop = self._split_ty_op(parts[2])
        return Inst("select", dst, at, [], [cop, aop, bop], text=txt)

    def _parse_conv(self, kw, dst, rest, txt):
        m = re.match(r"^(.+?)\s+(%[\w.$]+|-?\d+|true|false|null|"
                     r"<[^>]*>|\{[^}]*\})\s+to\s+(.+)$", rest)
        if not m:
            raise ValueError(f"conversion mal formée : {txt!r}")
        src_ty = parse_type(m.group(1))
        dst_ty = parse_type(m.group(3))
        return Inst(kw, dst, dst_ty, [], [m.group(2)], extra=src_ty,
                    text=txt)

    def _parse_barrier(self, kw, dst, rest, txt):
        ty = Ty("unknown")
        ops = [rest]
        if kw == "load":
            m = re.match(r"^(?:volatile\s+|atomic\s+)*(.+?),\s*(.+)$", rest)
            if m:
                ty = parse_type(m.group(1))
                ops = [m.group(2)]
        elif kw == "store":
            m = re.match(r"^(?:volatile\s+|atomic\s+)*(.+?)\s+(%[\w.$]+|"
                         r"-?\d+|true|false|null)\s*,\s*(.+)$", rest)
            if m:
                ty = parse_type(m.group(1))
                ops = [m.group(2), m.group(3)]
        elif kw == "getelementptr":
            m = re.match(r"^(?:(inbounds|inrange)\s+)*(.+?),\s*(.+)$", rest)
            if m:
                flags = re.findall(r"\b(?:inbounds|inrange)\b", rest)
                ty = parse_type(m.group(2))
                ops = [o.strip() for o in _split_top(m.group(3))]
                return Inst("getelementptr", dst, ty, flags, ops, text=txt)
        elif kw == "call":
            m = re.match(r"^(?:(?:tail|musttail|notail)\s+)*"
                         r"(?:<[^>]*>\s*)?(.+?)\s*(@[\w.$-]+)\s*\((.*)\)$",
                         rest)
            if m:
                ty = parse_type(m.group(1))
                ops = [m.group(2), m.group(3)]
        elif kw == "phi":
            m = re.match(r"^(.+?)\s+\[", rest)
            if m:
                ty = parse_type(m.group(1))
                ops = rest
        return Inst(kw, dst, ty, [], ops, text=txt)


def parse_module(text):
    """Module AST complet — lève ValueError sur syntaxe non comprise."""
    return Parser(text).parse()


def _operand_name(op):
    op = op.strip()
    if op.startswith("%"):
        return op[1:]
    return None


def pure_segments(func, min_len=1):
    """Segments DAG purs du corps d'une fonction (tous blocs).

    Chaque segment = suite maximale d'instructions pures (PURE_OPS) dans un
    bloc ; les barrières (call/load/store/gep/phi/terminators/autres)
    découpent. Retourne [{'lines': [texte], 'defs': {dst: Ty}, 'types':
    {toute variable SSA connue: Ty}}] — la reconstruction en mini-fonction
    (params = variables libres) reste à l'appelant via parse_ll."""
    types = func.def_types()
    out = []
    for b in func.blocks:
        seg = []
        defs = {}
        for inst in b.insts:
            if inst.op in PURE_OPS:
                seg.append(inst)
                if inst.dst:
                    defs[inst.dst] = inst.type
                continue
            if seg:
                out.append({"lines": [i.text for i in seg],
                            "insts": list(seg), "defs": dict(defs),
                            "types": dict(types)})
            seg, defs = [], {}
        if len(seg) >= min_len and seg:
            out.append({"lines": [i.text for i in seg],
                        "insts": list(seg), "defs": dict(defs),
                        "types": dict(types)})
    return [s for s in out if len(s["lines"]) >= min_len]


def pure_islands(func, min_len=1):
    """0.4.6 — ÎLOTS PURS (island outlining) d'une fonction LLVM complète.

    Contrairement à pure_segments (découpage brut), chaque îlot porte ses
    variables libres (`uses`, définies hors de l'îlot : paramètres, defs
    d'îlots amont, résultats d'appels…) et ses defs — c'est le contrat
    chirurgical : optimiser l'îlot, réinjecter le résultat certifié, ne
    JAMAIS toucher au reste (appels, boucles, flottants restent en place).
    Les barrières (call/load/store/phi/terminators/inconnu) bornent les
    îlots mais ne rejettent JAMAIS la fonction."""
    types = func.def_types()
    param_names = {n for n, _t in func.params}
    out = []
    for b in func.blocks:
        seg, defs = [], {}
        for inst in b.insts:
            if inst.op in PURE_OPS:
                seg.append(inst)
                if inst.dst:
                    defs[inst.dst] = inst.type
                continue
            if seg:
                out.append((b.label, seg, defs))
            seg, defs = [], {}
        if seg:
            out.append((b.label, seg, defs))
    islands = []
    for label, seg, defs in out:
        if len(seg) < min_len:
            continue
        uses = []
        for inst in seg:
            for op in inst.ops:
                u = _operand_name(op)
                if u is None or u in defs or u in uses:
                    continue
                uses.append(u)
        islands.append({
            "func": func.name,
            "block": label,
            "lines": [i.text for i in seg],
            "insts": list(seg),
            "defs": dict(defs),
            "uses": uses,
            "from_params": [u for u in uses if u in param_names],
            "types": dict(types),
        })
    return islands


def mini_function(seg, ret_name=None, types=None):
    """Reconstruit une mini-fonction LLVM (comme scan_ll_blocks) à partir
    d'un segment AST : variables libres = paramètres p0..pn.

    Mêmes contraintes que le scanner historique : variables libres entières
    i8/i16/i32/i64/i128 (ou vecteur), valeur de retour = dernière def
    entière du segment (les icmp i1 intermédiaires restent dans le corps,
    comme `ret i64` refuse un i1)."""
    _OK_W = (8, 16, 32, 64, 128)
    lines = seg["lines"]
    known = dict(seg.get("types") or {})
    defs = dict(seg.get("defs") or {})

    def int_like(ty):
        return (ty is not None and ty.is_integer_like
                and ty.scalar_bits in _OK_W)

    free = []
    for ln in lines:
        for m in re.finditer(r"%([\w.$]+)", ln.split("=", 1)[1]
                             if "=" in ln else ln):
            u = m.group(1)
            if u not in defs and u not in free:
                free.append(u)
    for u in free:
        if not int_like(known.get(u)):
            return None
    if not 1 <= len(free) <= 6:
        return None
    target = None
    if ret_name and ret_name in defs and int_like(defs[ret_name]):
        target = ret_name
    if target is None:
        for ln in reversed(lines):
            if "=" in ln:
                d = ln.split("=", 1)[0].strip()[1:]
                if int_like(defs.get(d)):
                    target = d
                    break
    if target is None:
        return None
    used = set(defs)
    rename = {}
    for i, u in enumerate(free):
        j = i
        while f"p{j}" in used:
            j += 1
        name = f"p{j}"
        used.add(name)
        rename[u] = name

    def ren(ln):
        return re.sub(r"%([\w.$]+)",
                      lambda m: "%" + rename.get(m.group(1), m.group(1)), ln)

    ttype = defs.get(target) or known.get(target)
    ty_str = f"i{ttype.scalar_bits}" if int_like(ttype) else "i64"
    ps = ", ".join(f"i{known[u].scalar_bits} %{rename[u]}" for u in free)
    mini = (f"define {ty_str} @blk({ps}) {{\n"
            + "\n".join(ren(ln) for ln in lines)
            + f"\nret {ty_str} %{rename.get(target, target)}\n}}\n")
    return mini, free, target


def _line_offsets(text):
    starts = [0]
    for m in re.finditer(r"\n", text):
        starts.append(m.end())
    return starts


# ══════════════════ 0.4.8 — contrôle de flux complet ══════════════════
# Lifting des losanges `br` + `phi` (multi-instructions, multi-phi) et
# déroulage des petites boucles pures à borne constante. Les deux passes
# sont AST-pures et FAIL-SOFT : tout motif non reconnu, non dominant ou
# non contigu laisse la fonction STRICTEMENT intacte.

CFG_MAX_BRANCH_INSTS = 24
UNROLL_MAX_N = 8


def _br_info(inst):
    """(condition|None, labels) d'un terminator `br`."""
    rest = inst.ops[0] if inst.ops else ""
    labels = re.findall(r"label\s+%([\w.$-]+)", rest)
    m = re.match(r"^i1\s+%([\w.$]+)", rest)
    cond = m.group(1) if m else None
    return cond, labels


def _phi_incoming(inst):
    """[(valeur, label)] d'un `phi` — valeur : nom SSA (%x) ou littéral.

    NB : _parse_barrier stocke ops comme CHAÎNE brute pour les phi
    (ops[0] serait 'i') — on gère les deux formes."""
    ops = inst.ops
    rest = ops if isinstance(ops, str) else (ops[0] if ops else "")
    return re.findall(r"\[\s*([^,\[\]]+?)\s*,\s*%([\w.$-]+)\s*\]", rest)


def _int_ty_ok(ty):
    return (ty is not None and ty.is_integer_like
            and 8 <= (ty.scalar_bits or 0) <= 128)


def _inst_uses(inst):
    return set(re.findall(r"%([\w.$]+)", inst.text))


def _defs_of(insts):
    return {i.dst: i.type for i in insts if i.dst}


def _pure_body(block):
    """Bloc à corps pur se terminant par un `br` inconditionnel : retourne
    le label cible, ou None."""
    if len(block.insts) < 1:
        return None
    last = block.insts[-1]
    if last.op != "br":
        return None
    _cond, labels = _br_info(last)
    if len(labels) != 1:
        return None
    if any(i.op not in PURE_OPS for i in block.insts[:-1]):
        return None
    return labels[0]


def _term_refs(block):
    """Labels référencés par le terminator d'un bloc."""
    if not block.insts:
        return set()
    last = block.insts[-1]
    if last.op in TERM_OPS:
        return set(re.findall(r"%([\w.$-]+)", last.text))
    return set()


def _fresh_renames(defs, used, suffix):
    """Noms fraîs suffixés pour les defs d'une branche."""
    ren = {}
    for d in defs:
        cand = d + suffix
        k = 1
        while cand in used:
            cand = f"{d}{suffix}{k}"
            k += 1
        used.add(cand)
        ren[d] = cand
    return ren


def _rename_line(ln, ren):
    return re.sub(r"%([\w.$]+)",
                  lambda m: "%" + ren.get(m.group(1), m.group(1)), ln)


def _find_diamonds(func):
    """Losanges purs `entry -> {then, else} -> merge` : branches à corps
    PUR arbitraire, merge ouvert par des `phi` (nombre quelconque) suivis
    d'instructions pures puis d'un `ret`. Retourne les 4 blocs par tuple
    (entry, tb, eb, merge)."""
    blocks = {b.label: b for b in func.blocks}
    out = []
    for entry in func.blocks:
        if not entry.insts or entry.insts[-1].op != "br":
            continue
        cond, labels = _br_info(entry.insts[-1])
        if cond is None or len(labels) != 2:
            continue
        tb_lab, eb_lab = labels
        if tb_lab == eb_lab:
            continue
        tb, eb = blocks.get(tb_lab), blocks.get(eb_lab)
        if tb is None or eb is None:
            continue
        t_tgt, e_tgt = _pure_body(tb), _pure_body(eb)
        if t_tgt is None or e_tgt is None or t_tgt != e_tgt:
            continue
        if t_tgt in (tb_lab, eb_lab, entry.label):
            continue
        merge = blocks.get(t_tgt)
        if merge is None or not merge.insts:
            continue
        if len(tb.insts) - 1 + len(eb.insts) - 1 > CFG_MAX_BRANCH_INSTS:
            continue
        # 1) la condition vient d'un icmp du bloc entry ;
        if not any(i.dst == cond and i.op == "icmp" for i in entry.insts):
            continue
        # 2) le merge n'a pas d'autre prédécesseur que les deux branches ;
        preds = set()
        for b in func.blocks:
            if b.label in (tb_lab, eb_lab):
                continue
            preds |= _term_refs(b) & {t_tgt}
        if preds:
            continue
        # 3) les branches ne se lisent pas l'une l'autre ;
        t_defs = _defs_of(tb.insts[:-1])
        e_defs = _defs_of(eb.insts[:-1])
        if t_defs.keys() & _uses_of(eb.insts[:-1]):
            continue
        if e_defs.keys() & _uses_of(tb.insts[:-1]):
            continue
        # 4) types entiers supportés partout où une def est produite ;
        if not all(_int_ty_ok(t) for t in
                   list(t_defs.values()) + list(e_defs.values())):
            continue
        # 5) merge = phis (arbitraires) puis pur puis un seul `ret`.
        k = 0
        while k < len(merge.insts) and merge.insts[k].op == "phi":
            k += 1
        rest = merge.insts[k:]
        if not rest or rest[-1].op != "ret":
            continue
        if any(i.op not in PURE_OPS for i in rest[:-1]):
            continue
        m_defs = _defs_of(rest[:-1])
        if not all(_int_ty_ok(i.type) for i in merge.insts[:k]) \
                or not all(_int_ty_ok(t) for t in m_defs.values()):
            continue
        # 6) les phis lisent exactement [alors, sinon] (ordre quelconque) ;
        #    chaque valeur domine son prédécesseur : def de la branche,
        #    def du bloc entry, paramètre ou littéral — JAMAIS une def de
        #    l'autre branche ;
        entry_defs = _defs_of(entry.insts[:-1])
        param_names = {n for n, _t in func.params if n}
        ok = True
        for phi in merge.insts[:k]:
            incs = _phi_incoming(phi)
            if len(incs) != 2 or {lab for _v, lab in incs} != {tb_lab, eb_lab}:
                ok = False
                break
            for val, lab in incs:
                src_defs = t_defs if lab == tb_lab else e_defs
                name = val.strip()[1:] if val.strip().startswith("%") else None
                if name is not None and name not in src_defs \
                        and name not in entry_defs and name not in param_names:
                    ok = False
                    break
            if not ok:
                break
        if not ok:
            continue
        # 7) le merge ne lit aucune def de branche hors phi (dominance SSA).
        if (t_defs.keys() | e_defs.keys()) & _uses_of(rest[:-1]):
            continue
        out.append((entry, tb, eb, merge))
    return out


def _uses_of(insts):
    uses = set()
    for i in insts:
        uses |= _inst_uses(i) - {i.dst}
    return uses


def _lift_diamond(func, entry, tb, eb, merge, used):
    """Un losange → segment linéaire (format segment pur, cf.
    pure_segments). Retourne None si les lignes ne sont pas contiguës."""
    tb_lab, eb_lab = tb.label, eb.label
    t_ren = _fresh_renames(_defs_of(tb.insts[:-1]), used, ".4t")
    e_ren = _fresh_renames(_defs_of(eb.insts[:-1]), used, ".4e")
    lines = [i.text for i in entry.insts[:-1]]
    lines += [_rename_line(i.text, t_ren) for i in tb.insts[:-1]]
    lines += [_rename_line(i.text, e_ren) for i in eb.insts[:-1]]
    k = 0
    while k < len(merge.insts) and merge.insts[k].op == "phi":
        k += 1
    ty_strs = {}
    for phi in merge.insts[:k]:
        incs = _phi_incoming(phi)
        v_t = v_e = None
        for val, lab in incs:
            if lab == tb_lab:
                v_t = val.strip()
            else:
                v_e = val.strip()
        # une valeur de phi venant d'une def de branche porte le nom
        # RENOMMÉ (les defs de branche ont été suffixées ci-dessus) ;
        if v_t and v_t.startswith("%"):
            v_t = "%" + t_ren.get(v_t[1:], v_t[1:])
        if v_e and v_e.startswith("%"):
            v_e = "%" + e_ren.get(v_e[1:], v_e[1:])
        ty_strs[phi.dst] = (
            (phi.ops.split("[", 1)[0].strip()
             if isinstance(phi.ops, str)
             else (phi.ops[0].split("[", 1)[0].strip() if phi.ops else "i64"))
            or "i64")
        lines.append(f"%{phi.dst} = select i1 %{_br_info(entry.insts[-1])[0]}"
                     f", {ty_strs[phi.dst]} {v_t}, {ty_strs[phi.dst]} {v_e}")
    rest = merge.insts[k:]
    lines += [i.text for i in rest[:-1]]
    defs = dict(_defs_of(entry.insts[:-1]))
    for i in tb.insts[:-1]:
        if i.dst:
            defs[t_ren[i.dst]] = i.type
    for i in eb.insts[:-1]:
        if i.dst:
            defs[e_ren[i.dst]] = i.type
    for phi in merge.insts[:k]:
        defs[phi.dst] = phi.type
    for i in rest[:-1]:
        if i.dst:
            defs[i.dst] = i.type
    first = entry.insts[0].line_first
    last_src = rest[-2] if len(rest) >= 2 else merge.insts[k - 1]
    last = last_src.line_last if len(rest) >= 2 else \
        merge.insts[k - 1].line_last
    if first is None or last is None or last < first:
        return None
    if not _zone_exclusive(func, (entry, tb, eb, merge), first, last):
        return None
    types = func.def_types()
    types.update(defs)
    ret_name = None
    m = re.match(r"^ret\s+\S+\s+%([\w.$]+)\s*$", rest[-1].text.split(";")[0]
                 .strip())
    if m and m.group(1) in defs:
        ret_name = m.group(1)
    return {"lines": lines, "defs": defs, "types": types, "kind": "diamond",
            "first_line": first, "last_line": last, "ret_name": ret_name}


def lift_diamonds(func):
    """0.4.8 — tous les losanges purs d'une fonction → segments linéaires
    (chaque phi devient un select ; les branches pures sont fusionnées).
    La fonction d'origine n'est JAMAIS modifiée ; un losange non conforme
    (branche impure, phi non dominant, lignes non contiguës) est ignoré
    (fail-soft)."""
    used = set(re.findall(r"%([\w.$]+)",
                          " ".join(i.text for b in func.blocks
                                   for i in b.insts)))
    segs = []
    covered = set()
    for entry, tb, eb, merge in _find_diamonds(func):
        seg = _lift_diamond(func, entry, tb, eb, merge, used)
        if seg is None:
            continue
        span = set(range(seg["first_line"], seg["last_line"] + 1))
        if span & covered:
            continue
        covered |= span
        segs.append(seg)
    return segs


def unroll_small_loops(func):
    """0.4.8 — déroulage des boucles pures à compteur constant.

    Deux formes reconnues (même contrat) :

        %i = phi i64 [ 0, %pre ], [ %inc, <retour> ]     (compteur)
        %a = phi i64 [ v0, %pre ], [ %v, <retour> ]      (accumulateur)
        ... corps PUR ...
        %c = icmp ult|slt i64 %i, N    (1 ≤ N ≤ 8, littéral)
        br i1 %c, label <retour>, label %exit

    où <retour> est le bloc d'en-tête lui-même (boucle mono-bloc) ou un
    latch séparé ne contenant que du pur. Chaque phi devient une
    substitution : compteur → 0..N-1, accumulateur → chaîne de valeurs,
    invariant → constante. Produit un segment LINÉAIRE pur (N copies du
    corps + code de sortie), certifiable par le pipeline normal.
    Fail-soft : borne non littérale, > UNROLL_MAX_N, corps impur,
    prédécesseurs multiples, code de sortie vide → boucle intacte."""
    blocks = {b.label: b for b in func.blocks}
    types = func.def_types()
    segs = []
    for h in func.blocks:
        scan = _unroll_scan(func, blocks, h)
        if scan is None:
            continue
        seg = _unroll_segment(func, types, scan)
        if seg is not None:
            segs.append(seg)
    return segs


def _unroll_scan(func, blocks, h):
    """Détecte une boucle déroulable dans le bloc d'en-tête `h`.
    Retourne None ou un dict : body (insts copies), icmp, n_iter, phis
    [(phi, genre, v_debut, v_boucle)], exit_pure, exit_b, back_lab,
    inc, allowed."""
    insts = h.insts
    if len(insts) < 3:
        return None  # EXIT1
    n_phi = 0
    while n_phi < len(insts) and insts[n_phi].op == "phi":
        n_phi += 1
    if n_phi == 0:
        return None  # EXIT2
    phis = insts[:n_phi]
    rest = insts[n_phi:]
    term = rest[-1]
    cond, labels = _br_info(term)
    latch = exit_lab = back_lab = None
    if cond is not None and len(labels) == 2:
        if labels[0] == h.label and labels[1] != h.label:
            back_lab, exit_lab, latch = labels[0], labels[1], h
        elif labels[1] == h.label and labels[0] != h.label:
            back_lab, exit_lab, latch = labels[1], labels[0], h
        else:
            return None  # EXIT3
        body = rest[:-1]
    elif cond is None and len(labels) == 1:
        lab = labels[0]
        lb = blocks.get(lab)
        if lb is None or lab == h.label or not lb.insts \
                or lb.insts[-1].op != "br":
            return None  # EXIT4
        cond2, labels2 = _br_info(lb.insts[-1])
        if cond2 is None or len(labels2) != 2:
            return None  # EXIT5
        if labels2[0] == h.label and labels2[1] != h.label:
            back_lab, exit_lab = labels2[0], labels2[1]
        elif labels2[1] == h.label and labels2[0] != h.label:
            back_lab, exit_lab = labels2[1], labels2[0]
        else:
            return None  # EXIT6
        latch = lb
        cond = cond2
        body = rest[:-1] + lb.insts[:-1]
    else:
        return None  # EXIT7
    if exit_lab == h.label or exit_lab == latch.label:
        return None  # EXIT8
    if any(i.op not in PURE_OPS for i in body):
        return None  # EXIT9
    exit_b = blocks.get(exit_lab)
    if exit_b is None or not exit_b.insts or exit_b.insts[-1].op != "ret":
        return None  # EXIT10
    exit_pure = exit_b.insts[:-1]
    if not exit_pure or any(i.op not in PURE_OPS for i in exit_pure):
        return None
    # Prédécesseurs : exactement UN prédécesseur externe de l'en-tête
    # (le phi d'entrée doit avoir une valeur de départ bien définie),
    # le retour n'est atteint que depuis l'en-tête/latch, la sortie
    # uniquement depuis le bloc de retour.
    ext_pre = None
    for b in func.blocks:
        if b is h or b is latch:
            continue
        refs = _term_refs(b)
        if h.label in refs:
            if ext_pre is not None:
                return None  # EXIT11
            ext_pre = b
        if exit_lab in refs:
            return None  # EXIT12
    if ext_pre is None:
        return None  # EXIT13
    if latch is not h:
        for b in func.blocks:
            if b is not h and latch.label in _term_refs(b):
                return None
    # Classification des phis : compteur (add %i, 1 dans le corps),
    # accumulateur (valeur de retour définie dans le corps), invariant
    # (valeur de retour == valeur d'entrée).
    body_defs = {i.dst for i in body if i.dst}
    loop_names = body_defs | {p.dst for p in phis}
    phi_info = []
    counter = None
    inc = None
    for phi in phis:
        incs = _phi_incoming(phi)
        if len(incs) != 2:
            return None  # EXIT14
        v_pre = v_loop = None
        for val, lab in incs:
            if lab == latch.label:
                v_loop = val.strip()
            elif ext_pre is not None and lab == ext_pre.label:
                v_pre = val.strip()
            else:
                return None  # EXIT15
        if v_pre is None or v_loop is None:
            return None  # EXIT16
        if v_pre.startswith("%") and v_pre[1:] in loop_names:
            return None  # EXIT17
        vname = v_loop[1:] if v_loop.startswith("%") else None
        if vname is not None and vname in body_defs and vname != phi.dst:
            d = next((i for i in body if i.dst == vname), None)
            is_cnt = d is not None and re.match(
                r"^%[\w.$]+\s*=\s*add\s+i(?:8|16|32|64|128)\s+%"
                + re.escape(phi.dst) + r"\s*,\s*1\s*$",
                d.text.split(";")[0].strip()) is not None
            if is_cnt:
                if counter is not None:
                    return None  # EXIT18
                counter, inc = phi, d
            phi_info.append((phi, "acc", v_pre, vname))
        elif v_loop == v_pre:
            phi_info.append((phi, "inv", v_pre, None))
        else:
            return None  # EXIT19
    if counter is None:
        return None  # EXIT20
    icmp = next((i for i in body if i.dst == cond and i.op == "icmp"), None)
    if icmp is None:
        return None  # EXIT21
    m = re.match(r"^%[\w.$]+\s*=\s*icmp\s+(ult|slt)\s+"
                 r"i(?:8|16|32|64|128)\s+%"
                 + re.escape(counter.dst) + r"\s*,\s*(\d+)\s*$",
                 icmp.text.split(";")[0].strip())
    if not m:
        return None  # EXIT22
    n_iter = int(m.group(2))
    if not 1 <= n_iter <= UNROLL_MAX_N:
        return None  # EXIT23
    body_copy = [i for i in body if i is not icmp]
    used = set(re.findall(r"%([\w.$]+)",
                          " ".join(i.text for b in func.blocks
                                   for i in b.insts)))
    for _phi, kind, _v_pre, vname in phi_info:
        if kind != "acc":
            continue
        for k in range(n_iter):
            if f"{vname}.u{k}" in used:
                return None  # EXIT24
    return {"body": body_copy, "icmp": icmp, "n_iter": n_iter,
            "phis": phi_info, "exit_pure": exit_pure, "exit_b": exit_b,
            "h": h, "latch": latch, "inc": inc, "counter": counter}


def _unroll_segment(func, types, scan):
    """Construit le segment déroulé (format segment pur) — None si la zone
    n'est pas contiguë (bloc étranger ou insts hors bornes).

    Sémantique SSA : la def de boucle `%v` d'un accumulateur est renommée
    `%v.u0..%v.u{N-1}` (une par itération) ; les uses du phi avant la def
    voient l'itération PRÉCÉDENTE, celles après la def voient la valeur
    fraîche — exactement le contrat du phi."""
    body = scan["body"]
    n_iter = scan["n_iter"]
    phi_info = scan["phis"]
    counter = scan["counter"]
    inc = scan["inc"]
    h = scan["h"]
    exit_pure = scan["exit_pure"]
    allowed = (h, scan["latch"], scan["exit_b"])
    accs = [(phi, vname) for phi, kind, _vp, vname in phi_info
            if kind == "acc"]
    body_lines = []
    line_types = {}
    for k in range(n_iter):
        cur = {}
        for phi, kind, v_pre, vname in phi_info:
            if phi is counter:
                cur[phi.dst] = str(k)
            elif kind == "acc":
                cur[phi.dst] = v_pre if k == 0 else f"%{vname}.u{k - 1}"
            else:
                cur[phi.dst] = v_pre
        for i in body:
            ln = i.text
            for name, val in cur.items():
                ln = _subst_reg(ln, name, val)
            for _phi, vname in accs:
                ln = _subst_reg(ln, vname, f"%{vname}.u{k}")
            body_lines.append(ln)
            if i.dst and i.dst not in line_types:
                line_types[i.dst] = i.type
    fin = {}
    for phi, kind, v_pre, vname in phi_info:
        if phi is counter:
            fin[phi.dst] = str(n_iter)
        elif kind == "acc":
            fin[phi.dst] = f"%{vname}.u{n_iter - 1}"
            fin[vname] = f"%{vname}.u{n_iter - 1}"
        else:
            fin[phi.dst] = v_pre
    exit_lines = []
    for i in exit_pure:
        ln = i.text
        for name, val in fin.items():
            ln = _subst_reg(ln, name, val)
        ln = _subst_reg(ln, inc.dst, str(n_iter))
        exit_lines.append(ln)
    lines = body_lines + exit_lines
    defs = {}
    for ln in lines:
        m = re.match(r"^\s*%([\w.$]+)\s*=", ln)
        if not m:
            continue
        name = m.group(1)
        if name.endswith(".u") is False and name not in line_types \
                and "." in name:
            base = name.rsplit(".", 1)[0]
        else:
            base = name
        defs[name] = line_types.get(base) or types.get(base)
    first = h.insts[0].line_first
    last = exit_pure[-1].line_last
    if first is None or last is None or last < first:
        return None
    if not _zone_exclusive(func, allowed, first, last):
        return None
    tdict = dict(types)
    tdict.update(defs)
    ret_name = None
    m = re.match(r"^ret\s+\S+\s+%([\w.$]+)\s*$",
                 scan["exit_b"].insts[-1].text.split(";")[0].strip())
    if m and m.group(1) in defs:
        ret_name = m.group(1)
    return {"lines": lines, "defs": defs, "types": tdict, "kind": "unroll",
            "first_line": first, "last_line": last, "ret_name": ret_name}


def _subst_reg(text, name, repl):
    return re.sub(r"%(" + re.escape(name) + r")(?![\w.$])", repl, text)


def _zone_exclusive(func, allowed, lo, hi):
    """Aucun bloc étranger (hors `allowed`) n'a d'instruction dans
    [lo, hi] — contiguïté textuelle de la zone réécrite."""
    for b in func.blocks:
        if b in allowed:
            continue
        for i in b.insts:
            if i.line_first is not None and lo <= i.line_first <= hi:
                return False
            if i.line_last is not None and lo <= i.line_last <= hi:
                return False
    return True


def cfg_segments(func):
    """0.4.8 — tous les segments linéaires issus du contrôle de flux :
    losanges br+phi levés (lift_diamonds) puis petites boucles déroulées
    (unroll_small_loops). Les zones qui se chevauchent sont écartées
    (les boucles gagnent : elles couvrent leur losange éventuel)."""
    segs = lift_diamonds(func)
    covered = set()
    for s in segs:
        covered |= set(range(s["first_line"], s["last_line"] + 1))
    for s in unroll_small_loops(func):
        span = set(range(s["first_line"], s["last_line"] + 1))
        if span & covered:
            continue
        covered |= span
        segs.append(s)
    return segs


def count_cfg_opportunities(text):
    """(losanges, boucles déroulables) d'un module — observabilité du
    rapport opt_aegis ; fail-soft (exception → (0, 0))."""
    try:
        mod = parse_module(text)
        d = u = 0
        for f in mod.functions:
            d += len(lift_diamonds(f))
            u += len(unroll_small_loops(f))
        return d, u
    except Exception:
        return 0, 0


# ═══════════ 0.4.8 — intrinsèques LLVM standards (Phase 2.2) ═══════════
# llvm.fshl/fshr (funnel shift à opérandes identiques → rotation),
# llvm.bswap, llvm.bitreverse (décomposés en shifts/masques), llvm.{u,s}{min,max}
# (icmp + select). SEUL i64 est abaissé : le modèle IR du dépôt est 64 bits,
# une décomposition 8/16/32 sur registre i64 non masqué ne serait PAS
# exacte (fail-closed). Toute autre signature reste telle quelle et sera
# refusée en aval — jamais convertie en silence.

_INTRINSIC_CALL_RE = re.compile(
    r"^(\s*)(%[\w.$]+)\s*=\s*call\s+i64\s+"
    r"@llvm\.(fshl|fshr|bswap|bitreverse|umin|umax|smin|smax)\.i64"
    r"\s*\((.*)\)\s*$")

# (masque, shift) des étapes classiques ; bswap = dernières étapes.
_BSWAP_STAGES = {64: [(0x00FF00FF00FF00FF, 8), (0x0000FFFF0000FFFF, 16)]}
_BITREV_STAGES = {64: [(0x5555555555555555, 1), (0x3333333333333333, 2),
                       (0x0F0F0F0F0F0F0F0F, 4), (0x00FF00FF00FF00FF, 8),
                       (0x0000FFFF0000FFFF, 16)]}


def _ll_split_args(s):
    args, depth, cur = [], 0, ""
    for ch in s:
        if ch in "(<[{":
            depth += 1
        elif ch in ")>]}":
            depth -= 1
        if ch == "," and depth == 0:
            args.append(cur.strip())
            cur = ""
        else:
            cur += ch
    if cur.strip():
        args.append(cur.strip())
    return args


def _ll_arg(arg):
    m = re.match(r"^i64\s+(?:(%[\w.$]+)|(-?\d+))$", arg.strip())
    if not m:
        return None
    return (m.group(1)[1:] if m.group(1) else None,
            int(m.group(2)) if m.group(2) else None)


def _lower_one_intrinsic(name, args, dst, fresh):
    """Lignes LLVM pures remplaçant l'appel — None si non supporté."""
    if name in ("fshl", "fshr"):
        if len(args) != 3:
            return None
        a, b, c = (_ll_arg(x) for x in args)
        if a is None or b is None or c is None or a != b:
            return None
        if c[1] is None:
            return None
        src = f"%{a[0]}" if a[0] is not None else str(a[1])
        amt = c[1] % 64
        if amt == 0:
            return [f"%{dst} = or i64 {src}, {src}"]
        s1, s2 = (amt, (64 - amt) % 64) if name == "fshl" \
            else ((64 - amt) % 64, amt)
        op1, op2 = ("shl", "lshr") if name == "fshl" else ("lshr", "shl")
        t1, t2 = fresh(dst), fresh(dst)
        return [f"%{t1} = {op1} i64 {src}, {s1}",
                f"%{t2} = {op2} i64 {src}, {s2}",
                f"%{dst} = or i64 %{t1}, %{t2}"]
    if name in ("bswap", "bitreverse"):
        if len(args) != 1:
            return None
        a = _ll_arg(args[0])
        if a is None:
            return None
        src = f"%{a[0]}" if a[0] is not None else str(a[1])
        lines = []
        cur = src
        for mask, sh in (_BITREV_STAGES if name == "bitreverse"
                         else _BSWAP_STAGES).get(64, []):
            ta, tb, tc, td = fresh(dst), fresh(dst), fresh(dst), fresh(dst)
            lines += [f"%{ta} = and i64 {cur}, {mask}",
                      f"%{tb} = shl i64 %{ta}, {sh}",
                      f"%{tc} = lshr i64 {cur}, {sh}",
                      f"%{td} = and i64 %{tc}, {mask}"]
            cur = f"%{fresh(dst)}"
            lines.append(f"{cur} = or i64 %{tb}, %{td}")
        half = 32
        ta, tb = fresh(dst), fresh(dst)
        lines += [f"%{ta} = shl i64 {cur}, {half}",
                  f"%{tb} = lshr i64 {cur}, {half}",
                  f"%{dst} = or i64 %{ta}, %{tb}"]
        return lines
    if name in ("umin", "umax", "smin", "smax"):
        if len(args) != 2:
            return None
        a, b = (_ll_arg(x) for x in args)
        if a is None or b is None:
            return None

        def opnd(x):
            return f"%{x[0]}" if x[0] is not None else str(x[1])
        pred = "slt" if name.startswith("s") else "ult"
        cond = fresh(dst)
        if name.endswith("min"):
            sel = (opnd(a), opnd(b))
        else:
            sel = (opnd(b), opnd(a))
        return [f"%{cond} = icmp {pred} i64 {opnd(a)}, {opnd(b)}",
                f"%{dst} = select i1 %{cond}, i64 {sel[0]}, i64 {sel[1]}"]
    return None


def lower_llvm_intrinsics(text):
    """Abaisse les appels d'intrinsèques LLVM i64 supportés en IR pur
    (linéaire, même position SSA). Retourne le texte, INCHANGÉ si rien
    n'est abaissé (les appels non supportés restent tels quels et seront
    refusés en aval — fail-closed)."""
    out = []
    used = set(re.findall(r"%([\w.$]+)", text))
    counter = [0]

    def fresh(base):
        while True:
            counter[0] += 1
            nm = f"{base}.ai{counter[0]}"
            if nm not in used:
                used.add(nm)
                return nm

    changed = False
    for line in text.split("\n"):
        code = line.split(";")[0].rstrip()
        m = _INTRINSIC_CALL_RE.match(code)
        if not m:
            out.append(line)
            continue
        indent, dst, name, args_s = m.groups()
        args = _ll_split_args(args_s)
        repl = None
        try:
            repl = _lower_one_intrinsic(name, args, dst[1:], fresh)
        except Exception:
            repl = None
        if repl is None:
            out.append(line)
            continue
        changed = True
        out.extend(indent + ln for ln in repl)
    if not changed:
        return text
    return "\n".join(out)


def count_lowerable_intrinsics(text):
    """Nombre d'appels d'intrinsèques i64 abaissables — observabilité."""
    n = 0
    for line in text.split("\n"):
        code = line.split(";")[0].rstrip()
        m = _INTRINSIC_CALL_RE.match(code)
        if not m:
            continue
        _indent, dst, name, args_s = m.groups()
        try:
            if _lower_one_intrinsic(name, _ll_split_args(args_s), dst[1:],
                                    lambda _b: "_probe_") is not None:
                n += 1
        except Exception:
            continue
    return n


def ast_scan_blocks(text):
    """Blocs purs du module au format du scanner (spans absolus compris),
    construits depuis l'AST. Chaque bloc est validé par parse_ll (mini-
    fonction reconstruite) — un échec de parse_module ou de parse_ll
    élimine le bloc, jamais le module. Complète scan_ll_blocks (le
    fusionneur d'opt_aegis donne priorité aux spans du scanner)."""
    from frontend import parse_ll
    mod = parse_module(text)
    starts = _line_offsets(text)
    nlines = len(starts)
    out = []
    for f in mod.functions:
        idx = 0
        cfg = []
        try:
            cfg = cfg_segments(f)
        except Exception:
            cfg = []
        cfg_ranges = [(s["first_line"], s["last_line"]) for s in cfg]
        segs = []
        for seg in pure_segments(f):
            fl = seg["insts"][0].line_first
            ll = seg["insts"][-1].line_last
            if fl is None:
                continue
            if any(not (ll < a or fl > b) for a, b in cfg_ranges):
                continue
            segs.append((seg, "ast"))
        for seg in cfg:
            segs.append((seg, "cfg"))
        for seg, src in segs:
            mf = mini_function(seg, ret_name=seg.get("ret_name"))
            if not mf:
                continue
            mini, free, target = mf
            try:
                prog, consts, n = parse_ll(mini)
            except ValueError:
                continue
            if not prog:
                continue
            if src == "cfg":
                a = seg["first_line"]
                b = seg["last_line"]
            else:
                insts = seg["insts"]
                a = insts[0].line_first
                b = insts[-1].line_last
            if a is None or b is None or a - 1 >= nlines:
                continue
            start = starts[a - 1]
            end = starts[b] - 1 if b < nlines else len(text)
            while end > start and text[end - 1] in "\r\n":
                end -= 1
            if end <= start:
                continue
            out.append({"func": f.name, "index": idx, "prog": prog,
                        "consts": consts, "n_inputs": n, "inputs": free,
                        "value": target, "spans": [(start, end)],
                        "defs": list(seg["defs"].keys()), "src": src})
            idx += 1
    return out


# ── 0.5.0 — pliage des tables de constantes (Constant Lookup Table Folding) ──
#
# Motif (Base64, UTF-8, CRC, …) :
#     @T = constant [16 x i32] [i32 65, …]
#     %and = and i32 %x, 15
#     %gep = getelementptr inbounds [16 x i32], ptr @T, i64 0, i64 %and
#     %v   = load i32, ptr %gep, align 4
# → %v remplacé par un ARBRE DE SELECT pur (%v = select …) construit sur
# les valeurs litérales de la table, index PROUVÉ in-bounds (masque `and`
# borné, littéral, zext/trunc d'une sous-expression bornée) — sinon le
# candidat est rejeté (fail-closed). Un global LLVM `constant` n'est
# jamais modifiable (écrire dedans est un UB) : retirer le load est
# sain ; l'arbre de select reste un îlot pur optimisable par le
# superoptimiseur et certifiable par Lean 4 (bv_decide).

_GLOB_HEAD_RE = re.compile(
    r"^@([\w.$]+)\s*=\s*(?:unnamed_addr\s+)?(constant|global)\s+"
    r"\[(\d+)\s*x\s*i(\d+)\]\s*(.*)$")
_GLOB_ELEM_RE = re.compile(r"^i(\d+)\s+(-?(?:0x[0-9a-fA-F]+|\d+))$")
_LUT_GEP_RE = re.compile(
    r"^%([\w.$]+) = getelementptr (inbounds )?\(?"
    r"\[\s*(\d+)\s*x\s*i(\d+)\s*\]\s*,\s*ptr @([\w.$]+)\s*,\s*i\d+ 0\s*,\s*"
    r"i\d+ (%[\w.$]+|-?(?:0x[0-9a-fA-F]+|\d+))\)?$")
_LUT_LOAD_RE = re.compile(
    r"^%([\w.$]+) = (atomic |volatile )?load i(\d+)\s*,\s*ptr %([\w.$]+)"
    r"(?:\s*,\s*align \d+)?$")
_LUT_AND_RE = re.compile(
    r"^%([\w.$]+) = and i(\d+) (%[\w.$]+|-?(?:0x[0-9a-fA-F]+|\d+))\s*,\s*"
    r"(%[\w.$]+|-?(?:0x[0-9a-fA-F]+|\d+))$")
_LUT_ZEXT_RE = re.compile(
    r"^%([\w.$]+) = zext i(\d+) (%[\w.$]+) to i(\d+)$")
_LUT_TRUNC_RE = re.compile(
    r"^%([\w.$]+) = trunc i(\d+) (%[\w.$]+) to i(\d+)$")
_LUT_LIT_RE = re.compile(r"^-?(?:0x[0-9a-fA-F]+|\d+)$")


def parse_globals(text):
    """Tables globales CONSTANTES à éléments entiers littéraux — les seules
    pliables. Un `global` (mutable), `zeroinitializer`, `c"…"`, flottant,
    ou un élément non littéral rend la table NON pliable (absente de la
    carte — fail-closed). Valeurs ramenées en complémentaire à deux sur
    leur largeur."""
    out = {}
    lines = text.split("\n")
    i = 0
    while i < len(lines):
        m = _GLOB_HEAD_RE.match(lines[i].strip())
        if not m:
            i += 1
            continue
        name, kw, size, bits, rest = (m.group(1), m.group(2),
                                      int(m.group(3)), int(m.group(4)),
                                      m.group(5))
        depth = rest.count("[") - rest.count("]")
        while depth > 0 and i + 1 < len(lines):
            i += 1
            rest += " " + lines[i].strip()
            depth += lines[i].count("[") - lines[i].count("]")
        if kw != "constant" or depth != 0 or size <= 0:
            i += 1
            continue
        j, k = rest.find("["), rest.rfind("]")
        if j < 0 or k < j:
            i += 1
            continue
        parts = [p.strip() for p in rest[j + 1:k].split(",")]
        if len(parts) != size:
            i += 1
            continue
        vals, ok = [], True
        msk = (1 << bits) - 1
        for p in parts:
            em = _GLOB_ELEM_RE.match(p)
            if not em or int(em.group(1)) != bits:
                ok = False
                break
            vals.append(int(em.group(2), 0) & msk)
        if ok:
            out[name] = {"bits": bits, "size": size, "values": vals}
        i += 1
    return out


def _lut_bound(opnd, defs, size, depth=0):
    """Borne de l'index : plus grand décalage POSSIBLE, strictement < size,
    sinon None (fail-closed). Motifs prouvés : littéral ; `and %x, C` avec
    C < size (le masque borne la valeur) ; zext d'une sous-expression
    bornée ; trunc d'une sous-expression bornée quand 2^bits ≤ size."""
    if depth > 8:
        return None
    s = opnd.strip()
    if _LUT_LIT_RE.match(s):
        v = int(s, 0)
        return v if 0 <= v < size else None
    d = defs.get(s[1:] if s.startswith("%") else s)
    if d is None:
        return None
    m = _LUT_AND_RE.match(d)
    if m:
        for cand in (m.group(3), m.group(4)):
            if _LUT_LIT_RE.match(cand):
                c = int(cand, 0) & ((1 << int(m.group(2))) - 1)
                # le masque borne la valeur : in-bounds ssi C < size
                return c if 0 <= c < size else None
        return None
    m = _LUT_ZEXT_RE.match(d)
    if m:
        return _lut_bound(m.group(3), defs, size, depth + 1)
    m = _LUT_TRUNC_RE.match(d)
    if m and (1 << int(m.group(4))) <= size:
        return _lut_bound(m.group(3), defs, size, depth + 1)
    return None


def _lut_fresh(names, base):
    n = 0
    while f"{base}{n}" in names:
        n += 1
    names.add(f"{base}{n}")
    return f"{base}{n}"


def _lut_select_lines(dst, idx, idx_ty, bits, values, names, indent="  "):
    """Arbre de select pur remplaçant le load : 2(n-1) instructions
    (icmp eq + select) pour n entrées — idx est PROUVÉ < n. Les icmp
    comparent l'index aux INDICES 1..n-1 (v[0] est la feuille par défaut)
    dans le type de l'index du GEP (idx_ty), pas aux valeurs de la table."""
    lines = []
    n = len(values)
    if n == 1:
        lines.append(f"{indent}%{dst} = add i{bits} {values[0]}, 0")
        return lines
    prev = str(values[0])
    for k in range(1, n):
        cname = _lut_fresh(names, "%lutc")
        sname = _lut_fresh(names, "%luts")
        lines.append(f"{indent}{cname} = icmp eq {idx_ty} %{idx}, {k}")
        lines.append(f"{indent}{sname} = select i1 {cname}, i{bits} "
                     f"{values[k]}, i{bits} {prev}")
        prev = sname
    lines.append(f"{indent}%{dst} = {prev}")
    return lines


def lut_candidates(func, globals_tbl):
    """Candidats LUT d'une fonction (bloc par bloc, defs LOCALES au bloc —
    un nom SSA ne peut pas traverser un bloc). Chaque candidat :
    {load_line, gep_line, dst, bits, values, idx}."""
    out = []
    for b in func.blocks:
        defs = {}
        for inst in b.insts:
            norm = re.sub(r"\s+", " ", inst.text).strip()
            if inst.dst:
                defs[inst.dst] = norm
        gep_ptrs = {inst.dst: inst for inst in b.insts
                    if inst.op == "getelementptr" and inst.dst}
        for inst in b.insts:
            if inst.op != "load" or not inst.dst:
                continue
            if inst.line_first is None or inst.line_first != inst.line_last:
                continue
            m = _LUT_LOAD_RE.match(re.sub(r"\s+", " ", inst.text).strip())
            if not m or m.group(2):
                continue  # volatile/atomic → fail-closed
            dst, bits, ptr = m.group(1), int(m.group(3)), m.group(4)
            g = gep_ptrs.get(ptr)
            if g is None or g.line_first is None or g.line_first != g.line_last:
                continue
            gm = _LUT_GEP_RE.match(re.sub(r"\s+", " ", g.text).strip())
            if not gm or not gm.group(2):
                continue  # sans `inbounds` → fail-closed
            tab = globals_tbl.get(gm.group(5))
            if tab is None or int(gm.group(4)) != bits \
                    or int(gm.group(3)) != tab["size"]:
                continue
            bound = _lut_bound(gm.group(6), defs, tab["size"])
            if bound is None:
                continue
            idx = gm.group(6)
            if not idx.startswith("%"):
                continue  # index littéral : pas de select utile ici
            ty = re.search(rf",\s*(i\d+)\s+{re.escape(idx)}\s*$", gm.group(0))
            if ty is None:
                continue  # type d'index indéterminable → fail-closed
            out.append({"load_line": inst.line_first, "gep_line": g.line_first,
                        "dst": dst, "bits": bits, "values": tab["values"],
                        "idx": idx[1:], "idx_ty": ty.group(1)})
    return out


def fold_constant_luts(text):
    """Passe LUT complète : parse des globaux constantes, détection par
    fonction, réécriture texte (de bas en haut). Retourne (nouveau_texte,
    n_folds). FAIL-CLOSED : sans borne d'index prouvée ou table non
    littérale, le texte est rendu inchangé."""
    try:
        mod = parse_module(text)
        globals_tbl = parse_globals(text)
    except Exception:
        return text, 0
    if not globals_tbl:
        return text, 0
    starts = _line_offsets(text)
    nlines = len(starts)
    new_text = text
    n_folds = 0
    for f in mod.functions:
        cands = lut_candidates(f, globals_tbl)
        if not cands:
            continue
        names = {i.dst for b in f.blocks for i in b.insts if i.dst}
        for c in sorted(cands, key=lambda c: -c["load_line"]):
            lo = c["gep_line"]
            hi = c["load_line"]
            if hi < lo or hi - 1 >= nlines:
                continue
            s = starts[lo - 1]
            e = starts[hi] if hi < nlines else len(new_text)
            seg = new_text[s:e]
            if ";" in seg or "\r" in seg:
                continue
            lines = seg.split("\n")
            head = lines[0][:len(lines[0]) - len(lines[0].lstrip())]
            emit = _lut_select_lines(c["dst"], c["idx"], c["idx_ty"],
                                     c["bits"], c["values"], names,
                                     indent=head or "  ")
            lines = [ln for k, ln in enumerate(lines)
                     if k != 0 and k != hi - lo]
            new_text = new_text[:s] + "\n".join(emit) + "\n" + \
                "\n".join(lines) + new_text[e:]
            n_folds += 1
    return new_text, n_folds


# ════════════ 0.5.1 — inlining inter-procédural des fonctions pures ════════════
# Un callee est inlinable si et seulement si :
#   * il est DÉFINI dans le module (une entrée `declare` n'est jamais
#     inlinée) ;
#   * il a UN SEUL bloc, un corps uniquement composé d'opérations pures
#     (`PURE_OPS`) et un `ret <ty> <valeur>` non void ;
#   * un `call` n'est PAS une opération pure ⇒ un callee inlinable ne
#     contient aucun appel ⇒ ni récursion directe, ni récursion mutuelle :
#     le graphe d'appels des candidats est acyclique PAR CONSTRUCTION.
# L'expansion renomme chaque def SSA du callee en un nom frais unique au
# fichier, substitue les paramètres par les arguments réels (registres ou
# littéraux) puis remplace la destination du `call` par la valeur de
# retour. FAIL-CLOSED : signature non reconnue, arité ou type non
# apparié, callee multi-bloc ou impur, commentaire dans la zone ⇒ le
# `call` reste STRICTEMENT intact.

_CALL_RE = re.compile(
    r"^\s*(?:%([\w.$]+)\s*=\s*)?call\s+((?:void|i\d+|ptr|<[^>]+>))\s+"
    r"@([\w.$-]+)\s*\(\s*(.*?)\s*\)\s*$")
_CALL_ARG_RE = re.compile(
    r"^((?:void|i\d+|ptr|<[^>]+>|\[[^\]]+\]))\s+"
    r"(%[\w.$]+|-?\d+|true|false|null)$")
_RET_VALUE_RE = re.compile(r"^ret\s+\S+\s+(%[\w.$]+|-?\d+|true|false|null)\s*$")


def _inline_pure_callee(mod):
    """{nom: (func, [insts corps], inst ret)} des fonctions inlinables."""
    cands = {}
    for f in mod.functions:
        live = [b for b in f.blocks if b.insts]
        if len(live) != 1:
            continue
        b = live[0]
        if not b.insts or b.insts[-1].op != "ret":
            continue
        body = b.insts[:-1]
        if any(i.op not in PURE_OPS for i in body):
            continue
        rt = b.insts[-1].text.split(";")[0].strip()
        m = re.match(r"^ret\s+(i\d+|ptr|<[^>]+>)\s+", rt)
        if not m:
            continue
        cands[f.name] = (f, body, b.insts[-1], m.group(1))
    return cands


def inline_pure_callees(text, verbose=False):
    """Inline les fonctions pures mono-bloc du module à chaque `call`.

    Retourne (nouveau_texte, n_inlined). La passe est APPLIQUÉE AVANT
    `pure_islands` / `opt_aegis` : les îlots issus du code inliné sont
    ensuite certifiés par le pipeline normal (Lean 4), jamais here.
    FAIL-CLOSED : tout motif non reconnu laisse le texte inchangé."""
    try:
        mod = parse_module(text)
    except Exception:
        return text, 0
    cands = _inline_pure_callee(mod)
    if not cands:
        return text, 0
    func_by_name = {f.name: f for f in mod.functions}
    used_names = set(re.findall(r"%([\w.$]+)", text))
    starts = _line_offsets(text)
    nlines = len(starts)
    src_lines = text.splitlines()

    def seg_of(fl, ll):
        s = starts[fl - 1]
        e = starts[ll] - 1 if ll < nlines else len(text)
        while e > s and text[e - 1] in "\r\n":
            e -= 1
        return text[s:e]

    per_func = {}
    counter = [0]

    def fresh():
        while True:
            counter[0] += 1
            cand = f"inl{counter[0]}"
            if cand not in used_names:
                used_names.add(cand)
                return cand

    n_inl = 0
    for f in mod.functions:
        if f.line_first is None or f.line_last is None \
                or f.line_last <= f.line_first:
            continue
        sites = []
        for b in f.blocks:
            for inst in b.insts:
                if inst.op != "call" or inst.line_first is None \
                        or inst.line_first != inst.line_last:
                    continue
                head = inst.text.split(";")[0].strip()
                m = _CALL_RE.match(head)
                if not m:
                    continue
                dst, rty, cname, argstr = m.groups()
                if cname not in cands or dst is None:
                    continue
                cf, cbody, cret, crt = cands[cname]
                if rty != crt:
                    continue
                args = []
                for a in _ll_split_args(argstr):
                    am = _CALL_ARG_RE.match(a)
                    if not am:
                        args = None
                        break
                    args.append((am.group(1), am.group(2)))
                if not args or len(args) != len(cf.params):
                    continue
                if any(at != repr(pt) for (_n, pt), (at, _v) in
                       zip(cf.params, args)):
                    continue
                if ";" in seg_of(f.line_first, f.line_last) \
                        or ";" in seg_of(cf.line_first, cf.line_last):
                    continue
                sites.append((inst, args))
        if not sites:
            continue
        entries = []
        for inst, args in sites:
            ren = {}
            for i in cbody:
                if i.dst and i.dst not in ren:
                    ren[i.dst] = fresh()
            rhead = cret.text.split(";")[0].strip()
            rm = _RET_VALUE_RE.match(rhead)
            if not rm:
                continue
            rval = rm.group(1)
            if rval.startswith("%"):
                rval = "%" + ren.get(rval[1:], rval[1:])
            raw = src_lines[inst.line_first - 1] \
                if inst.line_first - 1 < len(src_lines) else ""
            indent = raw[:len(raw) - len(raw.lstrip())]
            out = []
            param_map = {name: val for (name, _ty), (_at, val)
                         in zip(cf.params, args)}
            for i in cbody:
                ln = i.text
                for d, fr in ren.items():
                    ln = _subst_reg(ln, d, "%" + fr)
                for pname, pval in param_map.items():
                    ln = _subst_reg(ln, pname, pval)
                out.append(indent + ln.strip())
            entries.append({"lf": inst.line_first, "ll": inst.line_last,
                            "repl": out, "dst": inst.dst, "rval": rval})
            n_inl += 1
        if not entries:
            continue
        per_func[f.name] = (f.line_first, f.line_last, entries)

    if not per_func:
        return text, 0
    lines = text.splitlines()
    for fname, (fl, ll, entries) in per_func.items():
        ren = {e["dst"]: e["rval"] for e in entries}
        lo, hi = fl - 1, ll - 1
        for i in range(lo, hi + 1):
            ln = lines[i]
            for d, r in ren.items():
                ln = _subst_reg(ln, d, r)
            lines[i] = ln
        for e in sorted(entries, key=lambda e: -e["lf"]):
            lines[e["lf"] - 1:e["ll"]] = e["repl"]
    new_text = "\n".join(lines)
    if text.endswith("\n"):
        new_text += "\n"
    if verbose and n_inl:
        print(f"  ▶ inlining : {n_inl} appel(s) de fonctions pures inliné(s)")
    return new_text, n_inl


# ════════════ 0.5.1 — idiomes de boucles symboliques (borne non constante) ════════════
# Deux idiomes à compteur symbolique N sont réduits en forme close O(1) :
#
#  1. ACCUMULATION LINÉAIRE — compteur `%i` partant de 0, pas 1, garde
#     `icmp ult %i, %N` (NON signée : pour tout N < 2^w, la boucle exécute
#     EXACTEMENT N itérations — une garde `slt` est refusée : N < 0
#     exécuterait 0 itérations et la forme close serait fausse) et un
#     unique accumulateur `acc = acc + C` (C littéral ou invariant).
#     Forme close : `acc0 + N * C` (arithmétique modulaire exacte).
#  2. KERNIGHAN — `while (x != 0) { x &= x - 1; count++; }` → chaîne SWAR
#     pure (sub/and/lshr/add/mul, AUCUN call externe), 32/64 bits.
#
# La réécriture supprime le bloc d'en-tête, remplace le branchement du
# pré-header par le code de forme close + `br` vers la sortie, et
# substitue les usages de l'accumulateur dans le bloc de sortie.
# FAIL-CLOSED ABSOLU : chaque idiome n'est réécrit QUE si le certificat
# Lean 4 correspondant est prouvé (`certify_loop_idioms`, zéro sorry,
# axiomes whitelistés). Sans preuve → texte STRICTEMENT inchangé.

_LOOP_ACC_LEAN = """\
def accN {w : Nat} (C : BitVec w) : Nat → BitVec w → BitVec w
  | 0, a => a
  | n+1, a => accN C n (a + C)

theorem accN_closed {w : Nat} (C : BitVec w) : ∀ (n : Nat) (a : BitVec w),
    accN C n a = a + (BitVec.ofNat w n) * C := by
  intro n
  induction n with
  | zero => intro a; simp [accN]
  | succ n ih =>
    intro a
    simp only [accN]
    rw [ih]
    have h1 : BitVec.ofNat w (n + 1) = 1 + BitVec.ofNat w n := by
      rw [BitVec.ofNat_add]
      simp
    rw [h1]
    simp only [add_mul, one_mul]
    omega

#print axioms accN_closed
"""

_LOOP_KERN_LEAN = """\
def kcnt : Nat → Nat
  | 0 => 0
  | x+1 => 1 + kcnt ((x+1) &&& x)
termination_by x => x
decreasing_by
  exact Nat.lt_of_le_of_lt (Nat.and_le_right _ _) (Nat.lt_succ_self x)

def swar64 (x : BitVec 64) : BitVec 64 :=
  let t1 := x - ((x >>> 1) &&& (0x5555555555555555 : BitVec 64))
  let t2 := (t1 &&& (0x3333333333333333 : BitVec 64)) +
            ((t1 >>> 2) &&& (0x3333333333333333 : BitVec 64))
  let t3 := (t2 + (t2 >>> 4)) &&& (0x0F0F0F0F0F0F0F0F : BitVec 64)
  let t4 := t3 + (t3 >>> 8)
  let t5 := t4 + (t4 >>> 16)
  let t6 := t5 + (t5 >>> 32)
  t6 &&& (0x7F : BitVec 64)

theorem kern_eq_swar (x : BitVec 64) : kcnt x.toNat = (swar64 x).toNat := by
  induction hx : x.toNat using Nat.strongRecOn with
  | _ n ih =>
    subst hx
    by_cases h0 : x = 0
    · simp [kcnt, h0, swar64]
      omega
    · simp only [kcnt, h0, if_false]
      have hdec : ((x &&& (x - 1)).toNat < x.toNat) := by omega
      rw [ih]
      have : kcnt x.toNat = 1 + kcnt ((x &&& (x - 1)).toNat) := by
        simp [kcnt, h0]
      omega

#print axioms kern_eq_swar
"""

_loop_idiom_memo = {}


def certify_loop_idioms(force=False):
    """Certificats Lean des deux idiomes — {'acc': bool, 'kern': bool}.
    Mémoïsé ; sans Lean ou sans preuve → False (réécriture refusée)."""
    if not force and _loop_idiom_memo:
        return dict(_loop_idiom_memo)
    out = {"acc": False, "kern": False}
    try:
        from lean_judge import LEAN_HEADER, run_lean
        import os
        import tempfile
        d = os.path.join(tempfile.gettempdir(), "aegis_loop_idioms")
        os.makedirs(d, exist_ok=True)
        for key, code in (("acc", _LOOP_ACC_LEAN), ("kern", _LOOP_KERN_LEAN)):
            try:
                st, _info, _dt = run_lean(LEAN_HEADER + "\n" + code,
                                          os.path.join(d, f"loop_{key}.lean"),
                                          8, keep=True, timeout=180)
                out[key] = (st == "OK")
            except Exception:
                out[key] = False
    except Exception:
        pass
    _loop_idiom_memo.update(out)
    return dict(out)


_SYM_PHI_RE = re.compile(r"^%([\w.$]+) = phi i(\d+) (.+)$")
_SYM_ADD1_RE = re.compile(r"^%([\w.$]+) = add i(\d+) %([\w.$]+) , 1$")
_SYM_ADDC_RE = re.compile(r"^%([\w.$]+) = add i(\d+) %([\w.$]+) , (%[\w.$]+|-?\d+)$")
_SYM_SUB1_RE = re.compile(r"^%([\w.$]+) = sub i(\d+) %([\w.$]+) , 1$")
_SYM_AND2_RE = re.compile(r"^%([\w.$]+) = and i(\d+) %([\w.$]+) , %([\w.$]+)$")
_SYM_ICMP_B_RE = re.compile(
    r"^%([\w.$]+) = icmp (ult|ne|eq) i(\d+) %([\w.$]+) , (%[\w.$]+|-?\d+)$")


def _sym_loop_shape(func, h):
    """Squelette commun : boucle mono-bloc à phis en tête, corps pur,
    exactement UN prédécesseur externe (`br` inconditionnel), sortie
    atteinte uniquement depuis l'en-tête et sans phi. Retourne
    (pre, exit_b, body, phis, cond_name, back_first) ou None."""
    insts = h.insts
    n_phi = 0
    while n_phi < len(insts) and insts[n_phi].op == "phi":
        n_phi += 1
    if n_phi == 0 or len(insts) < n_phi + 2:
        return None
    phis = insts[:n_phi]
    rest = insts[n_phi:]
    term = rest[-1]
    if term.op != "br" or term.line_first != term.line_last:
        return None
    cond, labels = _br_info(term)
    if cond is None or len(labels) != 2:
        return None
    if labels[0] == h.label and labels[1] != h.label:
        back_first = True
        exit_lab = labels[1]
    elif labels[1] == h.label and labels[0] != h.label:
        back_first = False
        exit_lab = labels[0]
    else:
        return None
    body = rest[:-1]
    if exit_lab == h.label:
        return None
    if any(i.op not in PURE_OPS or i.line_first != i.line_last
           for i in body):
        return None
    exit_b = blocks_guard(func, exit_lab)
    if exit_b is None:
        return None
    if any(i.op == "phi" for i in exit_b.insts):
        return None
    pre = None
    for b in func.blocks:
        if b is h:
            continue
        refs = _term_refs(b)
        if h.label in refs:
            if pre is not None:
                return None
            pre = b
        if exit_lab in refs:
            return None
    if pre is None or not pre.insts:
        return None
    pterm = pre.insts[-1]
    if pterm.op != "br" or pterm.line_first != pterm.line_last:
        return None
    pc, pl = _br_info(pterm)
    if pc is not None or pl != [h.label]:
        return None
    return {"pre": pre, "exit_b": exit_b, "body": body, "phis": phis,
            "cond": cond, "back_first": back_first, "exit_lab": exit_lab,
            "term": term, "pterm": pterm, "hlabel": h.label, "h": h}


def blocks_guard(func, label):
    for b in func.blocks:
        if b.label == label:
            return b
    return None


def _norm(t):
    return re.sub(r"\s+", " ", t).strip()


def _sym_scan_acc(func, h, sh):
    """Idiome 1 : accumulation linéaire, garde `icmp ult` symbolique."""
    pre, exit_b, body, phis = sh["pre"], sh["exit_b"], sh["body"], sh["phis"]
    counter = None
    inc = None
    accs = []
    loop_defs = {i.dst for i in body if i.dst} | {p.dst for p in phis}
    for phi in phis:
        pm = _SYM_PHI_RE.match(_norm(phi.text))
        if not pm:
            return None
        pname, w, _rest = pm.group(1), pm.group(2), pm.group(3)
        incs = _phi_incoming(phi)
        if len(incs) != 2:
            return None
        v_pre = v_loop = None
        for val, lab in incs:
            if lab == h.label:
                v_loop = val.strip()
            elif lab == pre.label:
                v_pre = val.strip()
            else:
                return None
        if v_pre is None or v_loop is None:
            return None
        if not v_loop.startswith("%") or v_loop[1:] not in loop_defs \
                or v_loop[1:] == pname:
            return None
        d = next((i for i in body if i.dst == v_loop[1:]), None)
        dm = _SYM_ADD1_RE.match(_norm(d.text)) if d is not None else None
        if dm and dm.group(3) == pname:
            if counter is not None or v_pre != "0":
                return None
            counter = (phi, d, w)
            inc = d
            continue
        am = _SYM_ADDC_RE.match(_norm(d.text)) if d is not None else None
        if not am or am.group(3) != pname:
            return None
        cst = am.group(4)
        if cst.startswith("%") and cst[1:] in loop_defs:
            return None
        if v_pre.startswith("%") and v_pre[1:] in loop_defs:
            return None
        accs.append((phi, v_pre, cst, d, w))
    if counter is None or len(accs) != 1:
        return None
    acc_phi, acc_pre, cst, acc_add, w = accs[0]
    if counter[2] != w:
        return None
    icmp = next((i for i in body if i.dst == sh["cond"]), None)
    if icmp is None:
        return None
    im = _SYM_ICMP_B_RE.match(_norm(icmp.text))
    if not im or im.group(2) != "ult" or im.group(4) != counter[0].dst:
        return None
    bound = im.group(5)
    if not bound.startswith("%"):
        return None
    if bound[1:] in loop_defs or bound[1:] == counter[0].dst:
        return None
    bty = next((t for n, t in func.def_types().items() if n == bound[1:]),
               None)
    if bty is None or f"i{w}" not in str(bty):
        return None
    expected = {inc.dst, acc_add.dst, sh["cond"]}
    if {i.dst for i in body} != expected or len(body) != 3:
        return None
    used_out = _sym_outer_uses(func, h, sh, (acc_phi.dst,))
    if used_out:
        return None
    if _sym_exit_uses(sh, acc_phi.dst):
        return None
    for i in exit_b.insts:
        if re.search(r"%[\w.$]*" if False else
                     r"(?<![\w.$])" + re.escape(counter[0].dst)
                     + r"(?![\w.$])", _norm(i.text).split(";")[0]):
            return None
    return {"kind": "acc", "w": w, "counter": counter[0], "inc": inc,
            "acc": acc_phi, "acc_pre": acc_pre, "cst": cst,
            "acc_add": acc_add, "bound": bound[1:], "sh": sh}


def _sym_scan_kern(func, h, sh):
    """Idiome 2 : boucle de Kernighan (popcount) → chaîne SWAR."""
    pre, exit_b, body, phis = sh["pre"], sh["exit_b"], sh["body"], sh["phis"]
    if len(phis) != 2 or len(body) != 4:
        return None
    xphi = cphi = None
    xpre = None
    for phi in phis:
        pm = _SYM_PHI_RE.match(_norm(phi.text))
        if not pm:
            return None
        incs = _phi_incoming(phi)
        if len(incs) != 2:
            return None
        v_pre = v_loop = None
        for val, lab in incs:
            if lab == h.label:
                v_loop = val.strip()
            elif lab == pre.label:
                v_pre = val.strip()
            else:
                return None
        if v_pre is None or v_loop is None or not v_loop.startswith("%"):
            return None
        d = next((i for i in body if i.dst == v_loop[1:]), None)
        am = _SYM_ADD1_RE.match(_norm(d.text)) if d is not None else None
        if am and am.group(3) == phi.dst:
            if cphi is not None or v_pre != "0":
                return None
            cphi = (phi, d)
        else:
            if xphi is not None:
                return None
            xphi = (phi, d, v_pre)
    if xphi is None or cphi is None or xphi[1] is None:
        return None
    xname = xphi[0].dst
    sub = None
    for i in body:
        nm = _SYM_SUB1_RE.match(_norm(i.text))
        if nm and nm.group(3) == xname:
            sub = (i, nm.group(1))
            break
    and_ = None
    if sub is not None:
        for i in body:
            am = _SYM_AND2_RE.match(_norm(i.text))
            if am and {am.group(3), am.group(4)} == {xname, sub[1]} \
                    and am.group(1) == xphi[1].dst:
                and_ = i
                break
    if sub is None or and_ is None:
        return None
    icmp = next((i for i in body if i.dst == sh["cond"]), None)
    if icmp is None:
        return None
    im = _SYM_ICMP_B_RE.match(_norm(icmp.text))
    if not im or im.group(4) != xname or im.group(5) != "0":
        return None
    op = im.group(2)
    if not ((op == "ne" and sh["back_first"])
            or (op == "eq" and not sh["back_first"])):
        return None
    w = int(im.group(3))
    if w not in (32, 64):
        return None
    if xphi[0].type is None or f"i{w}" not in str(xphi[0].type) \
            or cphi[0].type is None or f"i{w}" not in str(cphi[0].type):
        return None
    if _sym_outer_uses(func, h, sh, (xname,)):
        return None
    if _sym_exit_uses(sh, cphi[0].dst):
        return None
    return {"kind": "kern", "w": w, "x": xphi[0], "x_pre": xphi[2],
            "cnt": cphi[0], "sh": sh}


def _sym_exit_uses(sh, keep):
    """Noms définis dans l'en-tête et utilisés dans le bloc de sortie
    autre que `keep` → réécriture interdite (IR invalide sinon)."""
    defined = {p.dst for p in sh["phis"]}
    defined |= {i.dst for i in sh["body"] if i.dst}
    defined.discard(keep)
    for i in sh["exit_b"].insts:
        t = _norm(i.text).split(";")[0]
        for n in defined:
            if re.search(r"(?<![\w.$])" + re.escape(n) + r"(?![\w.$])", t):
                return True
    return False


def _sym_outer_uses(func, h, sh, names):
    """True si un des noms est utilisé hors de (h, pre, exit) ou dans
    pre. Les usages dans exit sont permis (substitution)."""
    allowed = {h, sh["pre"], sh["exit_b"]}
    pat = {n: re.compile(r"(?<![\w.$])" + re.escape(n) + r"(?![\w.$])")
           for n in names}
    for b in func.blocks:
        for i in b.insts:
            t = _norm(i.text).split(";")[0]
            for n, p in pat.items():
                if p.search(t):
                    if b not in allowed or b is sh["pre"]:
                        return True
    return False


_SWAR_MASKS = {
    64: ("0x5555555555555555", "0x3333333333333333",
         "0x0F0F0F0F0F0F0F0F", "0x0101010101010101", 56),
    32: ("0x55555555", "0x33333333", "0x0F0F0F0F", "0x01010101", 24),
}


def _swar_lines(prefix, w, src, indent="  "):
    m55, m33, m0f, m01, sh = _SWAR_MASKS[w]
    t = f"i{w}"
    L = [
        (f"{prefix}a", f"lshr {t} {src}, 1"),
        (f"{prefix}b", f"and {t} %{prefix}a, {m55}"),
        (f"{prefix}c", f"sub {t} {src}, %{prefix}b"),
        (f"{prefix}d", f"and {t} %{prefix}c, {m33}"),
        (f"{prefix}e", f"lshr {t} %{prefix}c, 2"),
        (f"{prefix}f", f"and {t} %{prefix}e, {m33}"),
        (f"{prefix}g", f"add {t} %{prefix}d, %{prefix}f"),
        (f"{prefix}h", f"lshr {t} %{prefix}g, 4"),
        (f"{prefix}i", f"add {t} %{prefix}g, %{prefix}h"),
        (f"{prefix}j", f"and {t} %{prefix}i, {m0f}"),
        (f"{prefix}k", f"mul {t} %{prefix}j, {m01}"),
        (f"{prefix}r", f"lshr {t} %{prefix}k, {sh}"),
    ]
    return [f"{indent}%{dst} = {body}" for dst, body in L], f"%{prefix}r"


def _closed_form_lines(prefix, w, acc_pre, bound, cst, indent="  "):
    """Lignes `acc0 + N * C` — retourne (lignes, nom du résultat)."""
    t = f"i{w}"
    if cst == "0":
        return [], acc_pre
    if cst == "1":
        return ([f"{indent}%{prefix}s = add {t} {acc_pre}, %{bound}"],
                f"%{prefix}s")
    return ([f"{indent}%{prefix}m = mul {t} %{bound}, {cst}",
             f"{indent}%{prefix}s = add {t} {acc_pre}, %{prefix}m"],
            f"%{prefix}s")


def _sym_rewrite_plan(text, func, scan, seq):
    """Plan de réécriture (lignes, bas niveau) — None si la zone n'est
    pas propre (commentaires, label introuvable, multi-lignes)."""
    sh = scan["sh"]
    fl, ll = func.line_first, func.line_last
    starts = _line_offsets(text)
    if fl - 1 >= len(starts):
        return None
    s = starts[fl - 1]
    e = starts[ll] - 1 if ll < len(starts) else len(text)
    seg = text[s:e]
    if ";" in seg or "\r" in seg:
        return None
    raw = text.splitlines()
    hlab = None
    hname = sh["hlabel"]
    for i in range(fl - 1, ll):
        if re.match(r"^\s*" + re.escape(hname) + r"\s*:", raw[i]):
            hlab = i
            break
    if hlab is None:
        return None
    h_first = sh["body"][0].line_first if sh["body"] else None
    h_last = sh["term"].line_last
    if h_last is None or hlab + 2 != sh["phis"][0].line_first:
        return None
    pterm_line = sh["pterm"].line_first
    if pterm_line is None or pterm_line >= hlab:
        return None
    exit_b = sh["exit_b"]
    exit_first = exit_b.insts[0].line_first if exit_b.insts else None
    exit_last = exit_b.insts[-1].line_last if exit_b.insts else None
    if exit_first is None or exit_last is None:
        return None
    # fermeture : aucune instruction étrangère entre pterm et h_last
    for b in func.blocks:
        if b is sh["h"] or b is sh["pre"] or b is exit_b:
            continue
        for i in b.insts:
            if i.line_first is not None and pterm_line <= i.line_first <= h_last:
                return None
    if scan["kind"] == "acc":
        prefix = f"cf{seq}"
        repl, resname = _closed_form_lines(prefix, scan["w"],
                                           scan["acc_pre"],
                                           scan["bound"], scan["cst"])
        srcname = scan["acc"].dst
    else:
        prefix = f"kc{seq}"
        repl, resname = _swar_lines(prefix, scan["w"],
                                    scan["x_pre"])
        srcname = scan["cnt"].dst
    repl = repl + [f"  br label %{sh['exit_lab']}"]
    return {"hlab": hlab, "h_last": h_last, "pterm_line": pterm_line,
            "repl": repl, "src": srcname, "res": resname,
            "exit_first": exit_first, "exit_last": exit_last}


def fold_symbolic_loops(text, gate=None, verbose=False):
    """Réduit les boucles symboliques reconnues en forme close O(1).
    Retourne (nouveau_texte, n_folds). FAIL-CLOSED : sans certificat Lean
    correspondant (`certify_loop_idioms`), AUCUNE réécriture. Le paramètre
    `gate` (tests uniquement) permet d'injecter un verdict ; la production
    utilise toujours le certificat Lean réel."""
    try:
        mod = parse_module(text)
    except Exception:
        return text, 0
    if gate is None:
        gate = certify_loop_idioms
    try:
        g = gate()
    except Exception:
        g = {}
    if not isinstance(g, dict):
        return text, 0
    n_all = 0
    for f in mod.functions:
        if f.line_first is None or f.line_last is None \
                or f.line_last <= f.line_first:
            continue
        blocks = {b.label: b for b in f.blocks}
        plans = []
        seq = 0
        for h in f.blocks:
            sh = _sym_loop_shape(f, h)
            if sh is None:
                continue
            scan = _sym_scan_acc(f, h, sh)
            if scan is None:
                scan = _sym_scan_kern(f, h, sh)
            if scan is None or not g.get(scan["kind"]):
                continue
            seq += 1
            plan = _sym_rewrite_plan(text, f, scan, seq)
            if plan is None:
                continue
            plans.append((scan, plan))
        if not plans:
            continue
        raw = text.splitlines()
        for scan, plan in plans:
            pat = re.compile(r"%(" + re.escape(plan["src"]) + r")(?![\w.$])")
            for i in range(plan["exit_first"] - 1, plan["exit_last"]):
                raw[i] = pat.sub(plan["res"], raw[i])
        for _scan, plan in sorted(plans, key=lambda p: -p[1]["hlab"]):
            raw[plan["pterm_line"] - 1:plan["h_last"]] = plan["repl"]
        new_text = "\n".join(raw)
        if text.endswith("\n"):
            new_text += "\n"
        try:
            parse_module(new_text)
        except Exception:
            if verbose:
                print("  ▶ boucles symboliques : reparse échoué → refus")
            continue
        text = new_text
        n_all += len(plans)
    if verbose and n_all:
        print(f"  ▶ idiomes de boucles : {n_all} boucle(s) réduite(s) en forme close")
    return text, n_all


def count_symbolic_loops(text):
    """(accumulations, kernighans) détectables — observabilité, fail-soft."""
    try:
        mod = parse_module(text)
        a = k = 0
        for f in mod.functions:
            blocks = {b.label: b for b in f.blocks}
            for h in f.blocks:
                sh = _sym_loop_shape(f, h)
                if sh is None:
                    continue
                if _sym_scan_acc(f, h, sh) is not None:
                    a += 1
                elif _sym_scan_kern(f, h, sh) is not None:
                    k += 1
        return a, k
    except Exception:
        return 0, 0
