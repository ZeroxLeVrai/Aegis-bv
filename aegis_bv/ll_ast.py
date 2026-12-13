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
                 "line_first", "line_last")

    def __init__(self, name, ret_type, params):
        self.name = name
        self.ret_type = ret_type
        self.params = params
        self.blocks = []
        self.line_first = None
        self.line_last = None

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
        func = Func(name, ret_ty, params)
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
    rename = {u: f"p{i}" for i, u in enumerate(free)}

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
        for seg in pure_segments(f):
            mf = mini_function(seg)
            if not mf:
                continue
            mini, free, target = mf
            try:
                prog, consts, n = parse_ll(mini)
            except ValueError:
                continue
            if not prog:
                continue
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
                        "defs": list(seg["defs"].keys()), "src": "ast"})
            idx += 1
    return out
