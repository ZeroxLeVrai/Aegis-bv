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
import json
import os
import re
import subprocess
import threading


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


def _tokenize_py(text):
    """Liste de (kind, value, line) ; kinds : local/global/attr/meta/str/
    cstr/num/hex/id/punct. Les commentaires et espaces sont omis.
    Référence sémantique — le kernel Rust (ll_lexer.rs) est tenu de produire
    exactement le même flux ; il est validé par canary + tests d'équivalence."""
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


# ── Kernel lexer Rust (0.6.0 — chantier Python→Rust) ─────────────────────────
#
# Mesure honnête (fixture 369 Ko) : le tokenizer `re` tourne en C et le
# parse TSV d'un subprocess coûte plus que ce qu'il rapporte — brancher le
# kernel seul est une régression. Le VRAI goulot est le parser récursif
# pur-Python (62 % du temps de parse_module). Ce kernel est donc la
# PREMIÈRE BRIQUE du portage Rust du parser (0.6.0) : le parser Rust
# consommera ses tokens in-process, sans sérialisation. En attendant :
# opt-in via `AEGIS_RUST_LEX=1` (tests d'équivalence, benchmarks).
#
# Ce kernel n'est PAS dans le TCB : un lexer ne décide jamais d'un statut ;
# tout échec (rustc absent, compilation, sortie malformée, canary divergent)
# fait retomber sur _tokenize_py, la référence (fail-soft).

_LEXER_RS = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                         "ll_lexer.rs")
_LEXER_BUILD_DIR = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                                ".build")
_LEXER_BIN = os.path.join(_LEXER_BUILD_DIR, "aegis_lexer")
_LEXER_STAMP = os.path.join(_LEXER_BUILD_DIR, "lexer.stamp")
# Sous qemu-user (CI riscv64 : AEGIS_EMULATED=1), rustc est émulé et
# opt-level=3 + LTO rend la compilation extrêmement lente. Flags rapides
# en émulation : le binaire non optimisé reste parfait pour la validation
# d'équivalence (tests) ; la prod native garde l'optimisation maximale.
_EMULATED = bool(os.environ.get("AEGIS_EMULATED"))
_LEXER_FLAGS = (["-C", "opt-level=0"] if _EMULATED else
                ["-C", "opt-level=3", "-C", "lto=fat", "-C", "codegen-units=1",
                 "-C", "panic=abort", "-C", "strip=symbols"])
_LEXER_LOCK = threading.Lock()
_LEXER_OPT_IN = bool(os.environ.get("AEGIS_RUST_LEX"))
_LEXER_MIN_BYTES = 4096          # en dessous, le scanner Python est déjà rapide
_LEXER_KINDS = {"local", "global", "attr", "meta", "str", "cstr",
                "num", "hex", "id", "punct"}
_LEXER_CANARY = ('!meta !0 c"s" %a.b-1 = fadd i64 @g, -0x10 attr #0 ; c\n'
                 '"multi\\nligne" 1.5e+10 +0x1F << >> = 0x10 -6148914691236517206')
_LEXER_CANARY_CHECKED = False

# ── Kernel parser Rust (0.6.1 — roadmap P0) ─────────────────────────────────
#
# Fusion du lexer + parseur récursif en un seul binaire Rust in-process :
# supprime la sérialisation TSV intermédiaire. Le parser Python pur
# consomme 62 % du temps de parse_module (mesuré 0.6.0) ; le portage Rust
# vise ~2.5-3× sur les gros fichiers .ll. Activation : AEGIS_RUST_PARSE=1,
# défaut OFF. Fail-soft : toute erreur (rustc absent, compilation, exit(2),
# JSON malformé, canary divergent) → _parse_module_py (référence).
#
# Ce kernel n'est PAS dans la TCB : un parseur ne décide jamais d'un statut ;
# le juge reste Lean 4 + #print axioms.

_PARSER_RS = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                          "ll_parser.rs")
_PARSER_BUILD_DIR = _LEXER_BUILD_DIR
_PARSER_BIN = os.path.join(_PARSER_BUILD_DIR, "aegis_parser")
_PARSER_STAMP = os.path.join(_PARSER_BUILD_DIR, "parser.stamp")
_PARSER_FLAGS = _LEXER_FLAGS
_PARSER_LOCK = threading.Lock()
# 0.6.1 : kernel Rust ON par défaut (fallback fail-soft vers Python).
# Désactiver avec AEGIS_RUST_PARSE=0.
_PARSER_OPT_IN = os.environ.get("AEGIS_RUST_PARSE", "1").lower() not in (
    "0", "false", "off", "no", "")
_PARSER_MIN_BYTES = 4096         # en dessous, le coût de subprocess dépasse le gain
_PARSER_CANARY = ('define i64 @f(i64 noundef %x) {\n'
                  'entry:\n  %a = add i64 %x, 1\n  %b = mul i64 %a, 2\n'
                  '  %c = icmp slt i64 %b, 100\n'
                  '  %r = select i1 %c, i64 %b, i64 100\n'
                  '  ret i64 %r\n}\n')
_PARSER_CANARY_CHECKED = False


def _lexer_fingerprint():
    import hashlib
    h = hashlib.sha256()
    with open(_LEXER_RS, "rb") as f:
        h.update(f.read())
    h.update(b"\x00")
    h.update("\x00".join(_LEXER_FLAGS).encode())
    return h.hexdigest()[:16]


def _stamp_matches(path, fingerprint):
    try:
        with open(path, "r", encoding="ascii") as handle:
            return handle.read() == fingerprint
    except OSError:
        return False


def _compile_lexer():
    """Compile ll_lexer.rs si nécessaire (cache par empreinte). None si
    rustc est absent ou la compilation échoue."""
    if _EMULATED and not os.environ.get("AEGIS_RISCV_PREBUILT"):
        return None
    with _LEXER_LOCK:
        try:
            os.makedirs(_LEXER_BUILD_DIR, exist_ok=True)
            fp = _lexer_fingerprint()
            if (os.path.exists(_LEXER_BIN)
                    and _stamp_matches(_LEXER_STAMP, fp)):
                return _LEXER_BIN
            subprocess.run(["rustc"] + _LEXER_FLAGS
                           + ["-o", _LEXER_BIN, _LEXER_RS],
                           check=True, capture_output=True, timeout=120)
            with open(_LEXER_STAMP, "w") as f:
                f.write(fp)
            return _LEXER_BIN
        except Exception:
            return None


def _unescape(s):
    out = []
    i = 0
    while i < len(s):
        if s[i] == "\\" and i + 1 < len(s):
            c = s[i + 1]
            out.append({"n": "\n", "t": "\t", "r": "\r", "\\": "\\"}.get(c, c))
            i += 2
        else:
            out.append(s[i])
            i += 1
    return "".join(out)


def _run_lexer(binary, text):
    """Exécute le kernel ; retourne la liste de tokens ou None (échec)."""
    try:
        r = subprocess.run([binary], input=text.encode("utf-8"),
                           capture_output=True, timeout=300)
    except Exception:
        return None
    if r.returncode != 0:
        return None
    toks = []
    try:
        for raw in r.stdout.decode("utf-8").split("\n"):
            if not raw:
                continue
            kind, val, ln = raw.split("\t")
            if kind not in _LEXER_KINDS:
                return None
            toks.append((kind, _unescape(val), int(ln)))
    except Exception:
        return None
    return toks


def _tokenize_rust(text):
    """Tokenize via le kernel Rust, avec auto-validation : au premier appel
    du processus, un canary est lexé par les DEUX chemins et comparé — toute
    divergence désactive le kernel pour la durée du processus (fail-soft)."""
    global _LEXER_CANARY_CHECKED
    binary = _compile_lexer()
    if binary is None:
        return None
    if not _LEXER_CANARY_CHECKED:
        got = _run_lexer(binary, _LEXER_CANARY)
        if got is None or got != _tokenize_py(_LEXER_CANARY):
            _LEXER_CANARY_CHECKED = True
            return None
        _LEXER_CANARY_CHECKED = True
    return _run_lexer(binary, text)


def tokenize(text):
    """Tokenizer LLVM IR : référence Python par défaut (le scanner `re`
    tourne en C — plus rapide qu'un subprocess jusqu'au parser Rust natif).
    Avec `AEGIS_RUST_LEX=1`, le kernel Rust est utilisé au-delà de
    _LEXER_MIN_BYTES s'il compile et passe le canary. Même sortie, mêmes
    erreurs : un échec du kernel relance le chemin Python, qui lève le
    ValueError canonique."""
    if _LEXER_OPT_IN and len(text) >= _LEXER_MIN_BYTES:
        toks = _tokenize_rust(text)
        if toks is not None:
            return toks
    return _tokenize_py(text)


# ── Kernel parser Rust (0.6.1 — roadmap P0) ─────────────────────────────────

def _parser_fingerprint():
    import hashlib
    h = hashlib.sha256()
    with open(_PARSER_RS, "rb") as f:
        h.update(f.read())
    h.update(b"\x00")
    h.update("\x00".join(_PARSER_FLAGS).encode())
    return h.hexdigest()[:16]


def _compile_parser():
    """Compile ll_parser.rs si nécessaire (cache par empreinte). None si
    rustc est absent, la compilation échoue, ou si on est sous qemu-user
    (AEGIS_EMULATED) sans cache RISC-V précompilé : rustc émulé est trop
    lent — on retombe sur _parse_module_py (fail-soft, référence)."""
    if _EMULATED and not os.environ.get("AEGIS_RISCV_PREBUILT"):
        return None
    with _PARSER_LOCK:
        try:
            os.makedirs(_PARSER_BUILD_DIR, exist_ok=True)
            fp = _parser_fingerprint()
            if (os.path.exists(_PARSER_BIN)
                    and _stamp_matches(_PARSER_STAMP, fp)):
                return _PARSER_BIN
            subprocess.run(["rustc"] + _PARSER_FLAGS
                           + ["-o", _PARSER_BIN, _PARSER_RS],
                           check=True, capture_output=True, timeout=180)
            with open(_PARSER_STAMP, "w") as f:
                f.write(fp)
            return _PARSER_BIN
        except Exception:
            return None


def _run_parser(binary, text):
    """Exécute le kernel parser ; retourne le dict JSON Module ou None."""
    try:
        r = subprocess.run([binary], input=text.encode("utf-8"),
                           capture_output=True, timeout=300)
    except Exception:
        return None
    if r.returncode != 0:
        return None
    try:
        return json.loads(r.stdout.decode("utf-8"))
    except Exception:
        return None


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


def _parse_module_py(text):
    """Module AST complet — référence canonique Python. Lève ValueError sur
    syntaxe non comprise. (Ex-`parse_module`, renommé en 0.6.1 pour le
    branchement du kernel Rust P0.)"""
    return Parser(text).parse()


# ── Hydratation JSON → dataclasses (0.6.1 — roadmap P0) ─────────────────────

def _ty_from_json(d):
    if d is None:
        return Ty("unknown")
    kind = d.get("kind", "unknown")
    if kind == "int":
        return Ty("int", size=d.get("size"))
    if kind == "vec":
        return Ty("vec", size=d.get("size"), inner=_ty_from_json(d.get("inner")))
    if kind == "array":
        return Ty("array", size=d.get("size"), inner=_ty_from_json(d.get("inner")))
    if kind == "struct":
        return Ty("struct", inner=[_ty_from_json(f) for f in d.get("inner", [])])
    if kind == "named":
        return Ty("named", name=d.get("name"))
    return Ty(kind)


def _inst_from_json(d, resolve):
    # Clés courtes 0.6.1 ("o/d/t/f/p/e/x/a/b") avec fallback sur les clés
    # longues pour robustesse.
    g = lambda k, dk: d.get(k, d.get(dk))
    inst = Inst(g("o", "op") or "other", g("d", "dst"),
                resolve(g("t", "type")), g("f", "flags") or [],
                g("p", "ops") or [], extra=resolve(g("e", "extra")),
                text=g("x", "text") or "")
    inst.line_first = g("a", "line_first")
    inst.line_last = g("b", "line_last")
    return inst


def _module_from_json(d):
    # 0.6.1 : les types sont internés dans `types`/`t` et référencés par index
    # (réduction de la taille du JSON et du coût d'hydratation). Fallback :
    # dict de type inline toujours accepté.
    types_table = [_ty_from_json(t) for t in d.get("types", d.get("t", []))]

    def resolve(ref):
        if ref is None:
            return Ty("unknown")
        if isinstance(ref, int):
            return types_table[ref]
        return _ty_from_json(ref)

    module = Module()
    for fd in d.get("functions", d.get("f", [])):
        params = []
        for p in fd.get("params", fd.get("p", [])):
            pname, pty = p
            params.append((pname, resolve(pty)))
        func = Func(fd.get("name", fd.get("n", "")),
                    resolve(fd.get("ret_type", fd.get("r"))),
                    params,
                    noalias_params=frozenset(fd.get("noalias_params",
                                             fd.get("na")) or []))
        func.line_first = fd.get("line_first", fd.get("a"))
        func.line_last = fd.get("line_last", fd.get("z"))
        for bd in fd.get("blocks", fd.get("b", [])):
            block = Block(bd.get("label", bd.get("l", "entry")))
            block.insts = [_inst_from_json(id_, resolve)
                           for id_ in bd.get("insts", bd.get("i", []))]
            func.blocks.append(block)
        module.functions.append(func)
    module.declares = list(d.get("declares", d.get("d", [])))
    return module


def _parse_module_rust(text):
    """Parse via le kernel Rust ll_parser.rs. Retourne None en cas d'échec
    (fail-soft) : rustc absent, compilation échouée, exit(2), JSON invalide,
    ou canary divergent."""
    global _PARSER_CANARY_CHECKED
    binary = _compile_parser()
    if binary is None:
        return None
    if not _PARSER_CANARY_CHECKED:
        got = _run_parser(binary, _PARSER_CANARY)
        _PARSER_CANARY_CHECKED = True
        if got is None:
            return None
        # Vérification structurelle minimale du canary (clés courtes 0.6.1
        # "f"/"n" avec fallback sur les clés longues).
        try:
            funcs = got.get("functions", got.get("f", []))
            if len(funcs) != 1 or funcs[0].get("name", funcs[0].get("n")) != "f":
                return None
        except Exception:
            return None
    data = _run_parser(binary, text)
    if data is None:
        return None
    try:
        return _module_from_json(data)
    except Exception:
        return None


def parse_module(text):
    """Module AST complet — lève ValueError sur syntaxe non comprise.

    0.6.1 : avec `AEGIS_RUST_PARSE=1` et un texte ≥ _PARSER_MIN_BYTES octets,
    le kernel Rust ll_parser.rs est tentée en premier (gain ~2.5-3× mesuré
    sur les gros fichiers). Toute défaillance bascule silencieusement sur
    _parse_module_py (référence canonique, fail-soft)."""
    if _PARSER_OPT_IN and len(text) >= _PARSER_MIN_BYTES:
        module = _parse_module_rust(text)
        if module is not None:
            return module
    return _parse_module_py(text)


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
    r"^(\s*)(%[\w.$]+)\s*=\s*call\s+i(\d+)\s+"
    r"@llvm\.(fshl|fshr|bswap|bitreverse|umin|umax|smin|smax|cttz|ctlz)\.i\3"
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


def _ll_arg(arg, width=64):
    m = re.match(rf"^i{width}\s+(?:(%[\w.$]+)|(-?\d+))$", arg.strip())
    if not m:
        return None
    return (m.group(1)[1:] if m.group(1) else None,
            int(m.group(2)) if m.group(2) else None)


def _ll_i1_arg(arg):
    m = re.match(r"^i1\s+(true|false)$", arg.strip())
    return m.group(1) == "true" if m else None


def _lower_ctz_ctlz(name, width, args, dst, fresh):
    """Abaisse @llvm.cttz.iN / @llvm.ctlz.iN en IR pur (recherche
    dichotomique avec select, sans branchement). Pour x == 0 le résultat
    est N (conforme à is_zero_undef=false ; raffinement valide pour true).

    cttz : masque les k bits de poids FAIBLE, décale à DROITE (lshr).
    ctlz : masque les k bits de poids FORT, décale à GAUCHE (shl).
    Étapes k = N/2, N/4, ..., 1. Coût : 7 instructions par étape."""
    if width not in (8, 16, 32, 64) or len(args) != 2:
        return None
    val = _ll_arg(args[0], width)
    if val is None:
        return None
    _ll_i1_arg(args[1])  # flag is_zero_undef : ignoré (N pour x=0 valide dans
    # les deux modes — raffinement de l'indéfini)
    src = f"%{val[0]}" if val[0] is not None else str(val[1] & ((1 << width) - 1))
    m = (1 << width) - 1
    iszero = fresh(dst)
    lines = [f"%{iszero} = icmp eq i{width} {src}, 0"]
    cur = src
    count_reg = None
    k = width // 2
    shift_op = "lshr" if name == "cttz" else "shl"
    while k >= 1:
        if name == "cttz":
            mask = (1 << k) - 1
        else:
            mask = ((1 << k) - 1) << (width - k)
        mk = fresh(dst)
        zk = fresh(dst)
        sk = fresh(dst)
        ck = fresh(dst)
        ak = fresh(dst)
        lines.append(f"%{mk} = and i{width} {cur}, {mask}")
        lines.append(f"%{zk} = icmp eq i{width} %{mk}, 0")
        lines.append(f"%{sk} = {shift_op} i{width} {cur}, {k}")
        lines.append(f"%{ck} = select i1 %{zk}, i{width} %{sk}, i{width} {cur}")
        lines.append(f"%{ak} = select i1 %{zk}, i{width} {k}, i{width} 0")
        if count_reg is None:
            count_reg = ak
        else:
            nk = fresh(dst)
            lines.append(f"%{nk} = add i{width} %{count_reg}, %{ak}")
            count_reg = nk
        cur = f"%{ck}"
        k //= 2
    lines.append(f"%{dst} = select i1 %{iszero}, i{width} {width}, "
                 f"i{width} %{count_reg}")
    return lines


def _lower_one_intrinsic(name, args, dst, fresh, width=64):
    """Lignes LLVM pures remplaçant l'appel — None si non supporté."""
    if name in ("cttz", "ctlz"):
        return _lower_ctz_ctlz(name, width, args, dst, fresh)
    if width != 64:
        return None  # les autres intrinsèques ne sont supportés qu'en i64
    if name in ("fshl", "fshr"):
        if len(args) != 3:
            return None
        a, b, c = (_ll_arg(x, width) for x in args)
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
        a = _ll_arg(args[0], width)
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
        a, b = (_ll_arg(x, width) for x in args)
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
        indent, dst, width_s, name, args_s = m.groups()
        args = _ll_split_args(args_s)
        repl = None
        try:
            repl = _lower_one_intrinsic(name, args, dst[1:], fresh,
                                        width=int(width_s))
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
    """Nombre d'appels d'intrinsèques abaissables — observabilité."""
    n = 0
    for line in text.split("\n"):
        code = line.split(";")[0].rstrip()
        m = _INTRINSIC_CALL_RE.match(code)
        if not m:
            continue
        _indent, dst, width_s, name, args_s = m.groups()
        try:
            if _lower_one_intrinsic(name, _ll_split_args(args_s), dst[1:],
                                    lambda _b: "_probe_",
                                    width=int(width_s)) is not None:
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


# ══════════════ 0.5.1 Phase 1 — inlining inter-procédural sélectif ══════════════
#
# Les fonctions PURES définies dans le même module (corps entièrement en
# PURE_OPS + appels vers d'autres fonctions elles-mêmes inlinables, un seul
# bloc, un seul `ret`, paramètres et defs entiers 8..128 bits) ont leur corps
# injecté sur chaque site d'appel `%r = call iN @g(...)` du module, avec
# renommage SSA frais et branchement de retour propre (la valeur de retour
# de l'appelé devient directement %r).
#
# FAIL-CLOSED : une fonction récursive (directe ou mutuelle — cycle dans le
# graphe d'appels des fonctions de forme pure) n'est JAMAIS inlinée, pas plus
# qu'une fonction à barrière (load/store/gep/alloca/phi/volatile/atome), à
# plusieurs blocs, ou dont un site d'appel n'est pas une ligne canonique sans
# métadonnée. Le texte est alors rendu inchangé pour la partie refusée ; la
# fonction appelée reste définie dans le module (jamais supprimée).

INLINE_MAX_DEPTH = 8

_CALL_STMT_RE = re.compile(
    r"^(\s*)%([\w.$]+)\s*=\s*call\s+i(\d+)\s+@([\w.$-]+)\s*\((.*)\)\s*$")
_INLINE_ARG_RE = re.compile(
    r"^i(\d+)\s+(%[\w.$]+|-?\d+|true|false|null)$")
_INLINE_RET_RE = re.compile(r"^ret\s+i(\d+)\s+(%[\w.$]+|-?\d+)\s*$")


def _call_site(line):
    """Site d'appel canonique `%r = call iN @g(args)` — dict ou None."""
    if ";" in line or "!" in line:
        return None
    m = _CALL_STMT_RE.match(line)
    if not m:
        return None
    return {"indent": m.group(1), "dst": m.group(2), "bits": int(m.group(3)),
            "callee": m.group(4), "args": m.group(5)}


def _live_blocks(func):
    """Blocs non vides (le parseur ouvre un bloc `entry` fantôme vide dès
    que la fonction commence par une étiquette)."""
    return [b for b in func.blocks if b.insts]


def _call_callees(func):
    """Noms des cibles @g des `call` du corps d'une fonction (hors ret)."""
    out = []
    for b in _live_blocks(func):
        for i in b.insts:
            if i.op != "call" or i is b.insts[-1]:
                continue
            m = re.search(r"@([\w.$-]+)", i.text)
            if m:
                out.append(m.group(1))
    return out


def _inline_shaped(func):
    """Forme inlinable : UN bloc (hors bloc fantôme vide), pas de phi,
    corps en PURE_OPS ∪ {call}, un seul `ret iN %v|<lit>` final,
    paramètres et defs entiers 8..128."""
    live = _live_blocks(func)
    if len(live) != 1:
        return False
    b = live[0]
    if b.insts[-1].op != "ret":
        return False
    if _INLINE_RET_RE.match(b.insts[-1].text) is None:
        return False
    for i in b.insts[:-1]:
        if i.op not in PURE_OPS and i.op != "call":
            return False
        if not i.dst:
            return False
    for _n, t in func.params:
        if not _int_ty_ok(t):
            return False
    if not _int_ty_ok(func.ret_type):
        return False
    return all(_int_ty_ok(t) for t in func.def_types().values())


def _recursive_pure(shaped):
    """Fonctions de forme pure prises dans un cycle de leur graphe d'appels
    (récursion directe ou mutuelle) — rejetées fail-closed."""
    graph = {n: [c for c in _call_callees(f) if c in shaped]
             for n, f in shaped.items()}
    color = {}
    out = set()

    def dfs(n):
        color[n] = 1
        for c in graph.get(n, ()):
            st = color.get(c, 0)
            if st == 1:
                out.add(c)
            elif st == 0:
                dfs(c)
        color[n] = 2

    for n in graph:
        if color.get(n, 0) == 0:
            dfs(n)
    return out


def inline_analysis(mod):
    """(inlineable, shaped, recursive) — carte des fonctions inlinables du
    module (point fixe : une fonction de forme pure dont tous les appels
    visent des fonctions déjà inlinables devient inlinable), l'ensemble des
    fonctions de forme pure, et l'ensemble des fonctions récursives
    rejetées."""
    shaped = {}
    for f in mod.functions:
        if _inline_shaped(f):
            shaped[f.name] = f
    if len(shaped) != len({f.name for f in mod.functions
                           if f.name in shaped}):
        # nom dupliqué : aucune des deux n'est inlinable (fail-closed)
        dupes = {f.name for f in mod.functions if f.name in shaped}
        for d in dupes:
            shaped.pop(d, None)
    inlineable = {n: f for n, f in shaped.items()
                  if not _call_callees(f)}
    changed = True
    while changed:
        changed = False
        for n, f in shaped.items():
            if n in inlineable:
                continue
            cts = _call_callees(f)
            if cts and all(c in inlineable for c in cts):
                inlineable[n] = f
                changed = True
    return inlineable, shaped, _recursive_pure(shaped)


def _inline_fresh(base, used, counter):
    while True:
        counter[0] += 1
        nm = f"{base}.inl{counter[0]}"
        if nm not in used:
            used.add(nm)
            return nm


def _inline_subst(line, sub):
    """Substitue les %noms mappés (frontières exactes) dans une ligne."""
    for name, repl in sub.items():
        line = re.sub(r"%(" + re.escape(name) + r")(?![\w.$])", repl, line)
    return line


def _expand_call(cf, site, used, counter, inlineable, max_depth, depth=0,
                 indent=""):
    """Lignes LLVM remplaçant un site d'appel vers la fonction pure `cf`.

    Les paramètres sont liés aux opérandes du site ; chaque def du corps
    reçoit un nom SSA frais (suffixe .inl<k>) ; la valeur retournée devient
    %<dst du site> (branchement de retour propre : la def de la valeur de
    retour EST l'affectation de %dst). None si un motif non supporté est
    rencontré (fail-closed : le site reste tel quel)."""
    if depth > max_depth:
        return None
    args = []
    for a in _ll_split_args(site["args"]):
        m = _INLINE_ARG_RE.match(a.strip())
        if not m:
            return None
        args.append((int(m.group(1)), m.group(2)))
    if len(args) != len(cf.params):
        return None
    if cf.ret_type.scalar_bits != site["bits"]:
        return None
    sub = {}
    for (pname, pty), (abits, aop) in zip(cf.params, args):
        if pty.scalar_bits != abits:
            return None
        sub[pname] = aop
    rm = _INLINE_RET_RE.match(_live_blocks(cf)[0].insts[-1].text)
    if not rm:
        return None
    rbits, rval = int(rm.group(1)), rm.group(2)
    ret_name = rval[1:] if rval.startswith("%") else None
    if ret_name is not None and ret_name not in sub \
            and ret_name not in cf.def_types():
        return None
    lines = []
    for inst in _live_blocks(cf)[0].insts[:-1]:
        ln = inst.text
        if inst.op == "call":
            cs = _call_site(ln)
            if cs is None:
                return None
            cf2 = inlineable.get(cs["callee"])
            if cf2 is None:
                return None
            ndst = site["dst"] if cs["dst"] == ret_name \
                else _inline_fresh(cs["dst"], used, counter)
            repl = _expand_call(cf2, cs, used, counter, inlineable,
                                max_depth, depth + 1, indent)
            if repl is None:
                return None
            if cs["dst"] != ret_name:
                sub[cs["dst"]] = "%" + ndst
            lines.extend(repl)
            continue
        if inst.dst:
            if inst.dst == ret_name:
                sub[inst.dst] = "%" + site["dst"]
            else:
                sub[inst.dst] = "%" + _inline_fresh(inst.dst, used, counter)
        lines.append(indent + _inline_subst(ln, sub))
    param_names = {n for n, _t in cf.params}
    if ret_name is None or ret_name in param_names:
        operand = rval if ret_name is None else sub[rval[1:]]
        lines.append(f"{indent}%{site['dst']} = add i{rbits} {operand}, 0")
    return lines


def inline_pure_callees(text, max_depth=INLINE_MAX_DEPTH):
    """Passe d'inlining sélectif des fonctions pures du module (0.5.1
    Phase 1). Retourne (nouveau_texte, n_inlined) ; les sites d'appels vers
    des fonctions non inlinables (récursives, impures, multi-blocs) ou non
    canoniques restent STRICTEMENT inchangés (fail-closed)."""
    try:
        mod = parse_module(text)
    except Exception:
        return text, 0
    inlineable, _shaped, _rec = inline_analysis(mod)
    if not inlineable:
        return text, 0
    starts = _line_offsets(text)
    nlines = len(starts)
    edits = []
    n = 0
    for f in mod.functions:
        if f.line_first is None or f.line_last is None \
                or f.line_last <= f.line_first or f.line_last > nlines:
            continue
        s = starts[f.line_first - 1]
        e = starts[f.line_last] - 1 if f.line_last < nlines else len(text)
        while e > s and text[e - 1] in "\r\n":
            e -= 1
        seg = text[s:e]
        if ";" in seg or "!" in seg or "\r" in seg:
            continue
        seg_lines = seg.split("\n")
        used = set(re.findall(r"%([\w.$]+)", text))
        counter = [0]
        out = []
        changed = False
        for ln in seg_lines:
            site = _call_site(ln)
            cf = inlineable.get(site["callee"]) if site else None
            repl = _expand_call(cf, site, used, counter, inlineable,
                                max_depth, indent=site["indent"]) \
                if cf is not None else None
            if repl is None:
                out.append(ln)
                continue
            out.extend(repl)
            changed = True
            n += 1
        if changed:
            edits.append((s, e, "\n".join(out)))
    for s, e, repl in sorted(edits, key=lambda t: -t[0]):
        text = text[:s] + repl + text[e:]
    return text, n


# ══════════════ 0.5.1 Phase 2 — idiomes de boucles symboliques ══════════════
#
# Au-delà du déroulage borné (N ≤ 8), deux idiomes à borne NON constante
# sont réduits en formule fermée exacte :
#
#   1. accumulation linéaire   while (i <u N) { acc += C; i += 1; }
#        → acc_final = acc0 + N * C   (induction/arithmétique, `omega` ;
#          garde `icmp ult` ⇒ exactement N itérations pour tout N) ;
#   2. boucle de Kernighan     while (x != 0) { x &= x - 1; count += 1; }
#        → count_final = popcount(x0), abaissée en réduction SWAR PURE
#          (sans call externe), prouvée par `bv_decide` sur 32/64 bits.
#
# FAIL-CLOSED : tout motif non reconnu (garde `slt`, compteur non canonique,
# prédécesseurs multiples, exit impur, corps à defs étrangères, uses hors
# zone) laisse la boucle STRICTEMENT intacte ; la réécriture n'a lieu que
# si le certificat Lean 4 correspondant est prouvé (sans Lean : aucun
# changement).

LOOP_SWAR_WIDTHS = (32, 64)


def _sym_loop_shape(func, blocks, h):
    """Structure commune header/latch/exit d'une boucle mono-bloc (ou latch
    séparé pur) — miroir de _unroll_scan sans la borne littérale. Retourne
    None ou (phis, body, cond, icmp, ext_pre, latch, exit_b, exit_pure)."""
    insts = h.insts
    if len(insts) < 3:
        return None
    n_phi = 0
    while n_phi < len(insts) and insts[n_phi].op == "phi":
        n_phi += 1
    if n_phi == 0 or n_phi != 2:
        return None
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
            return None
        body = rest[:-1]
    elif cond is None and len(labels) == 1:
        lab = labels[0]
        lb = blocks.get(lab)
        if lb is None or lab == h.label or not lb.insts \
                or lb.insts[-1].op != "br":
            return None
        cond2, labels2 = _br_info(lb.insts[-1])
        if cond2 is None or len(labels2) != 2:
            return None
        if labels2[0] == h.label and labels2[1] != h.label:
            back_lab, exit_lab = labels2[0], labels2[1]
        elif labels2[1] == h.label and labels2[0] != h.label:
            back_lab, exit_lab = labels2[1], labels2[0]
        else:
            return None
        latch = lb
        cond = cond2
        body = rest[:-1] + lb.insts[:-1]
    else:
        return None
    if exit_lab == h.label or exit_lab == latch.label:
        return None
    if any(i.op not in PURE_OPS for i in body):
        return None
    exit_b = blocks.get(exit_lab)
    if exit_b is None or not exit_b.insts or exit_b.insts[-1].op != "ret":
        return None
    exit_pure = exit_b.insts[:-1]
    if not exit_pure or any(i.op not in PURE_OPS for i in exit_pure):
        return None
    ext_pre = None
    for b in func.blocks:
        if b is h or b is latch:
            continue
        refs = _term_refs(b)
        if h.label in refs:
            if ext_pre is not None:
                return None
            ext_pre = b
        if exit_lab in refs:
            return None
    if ext_pre is None:
        return None
    if latch is not h:
        for b in func.blocks:
            if b is not h and latch.label in _term_refs(b):
                return None
    return phis, body, cond, ext_pre, latch, exit_b, exit_pure


def _sym_phi_pair(phis, body, ext_pre, latch):
    """Classe les deux phis (compteur / porteur) ; retourne (counter, inc,
    other, other_kind, v_pre) ou None. Le compteur suit `add %i, 1` ; le
    second phi porte l'accumulateur (add %acc, <lit>) ou x (Kernighan)."""
    body_defs = {i.dst for i in body if i.dst}
    loop_names = body_defs | {p.dst for p in phis}
    counter = inc = None
    others = []
    for phi in phis:
        incs = _phi_incoming(phi)
        if len(incs) != 2:
            return None
        v_pre = v_loop = None
        for val, lab in incs:
            if lab == latch.label:
                v_loop = val.strip()
            elif ext_pre is not None and lab == ext_pre.label:
                v_pre = val.strip()
            else:
                return None
        if v_pre is None or v_loop is None:
            return None
        if v_pre.startswith("%") and v_pre[1:] in loop_names:
            return None
        vname = v_loop[1:] if v_loop.startswith("%") else None
        if vname is not None and vname in body_defs and vname != phi.dst:
            d = next((i for i in body if i.dst == vname), None)
            is_cnt = d is not None and re.match(
                r"^%[\w.$]+\s*=\s*add\s+i(?:8|16|32|64|128)\s+%"
                + re.escape(phi.dst) + r"\s*,\s*1\s*$",
                d.text.split(";")[0].strip()) is not None
            if is_cnt:
                if counter is not None:
                    return None
                counter, inc = phi, d
            else:
                others.append((phi, v_pre, vname))
        elif v_loop == v_pre:
            others.append((phi, v_pre, None))
        else:
            return None
    if counter is None or len(others) != 1:
        return None
    return counter, inc, others[0]


def _sym_loop_uses_outside(func, allowed, names):
    """True si un nom SSA défini dans la boucle est utilisé hors de la
    zone (blocs étrangers) — rejet fail-closed."""
    for b in func.blocks:
        if b in allowed:
            continue
        for i in b.insts:
            for nm in names:
                if re.search(r"%(" + re.escape(nm) + r")(?![\w.$])",
                             i.text):
                    return True
    return False


def _loop_fresh(base, suffixes, used):
    """Nom de base frais pour toutes les variantes suffixées du segment."""
    k = 0
    while any(f"{base}{sfx}{k if sfx else ''}" in used
              for sfx in suffixes):
        k += 1
    for sfx in suffixes:
        used.add(f"{base}{sfx}{k if sfx else ''}")
    return f"{base}{k}"


def _linear_acc_scan(func, blocks, h):
    """Boucle d'accumulation linéaire à borne symbolique N — None ou dict."""
    shp = _sym_loop_shape(func, blocks, h)
    if shp is None:
        return None
    phis, body, cond, ext_pre, latch, exit_b, exit_pure = shp
    pr = _sym_phi_pair(phis, body, ext_pre, latch)
    if pr is None:
        return None
    counter, inc, (other, v_pre, vname) = pr
    if vname is None:
        return None
    icmp = next((i for i in body if i.dst == cond and i.op == "icmp"), None)
    if icmp is None:
        return None
    m = re.match(r"^%[\w.$]+\s*=\s*icmp\s+ult\s+i(\d+)\s+%"
                 + re.escape(counter.dst) + r"\s*,\s*(%[\w.$]+)\s*$",
                 icmp.text.split(";")[0].strip())
    if not m:
        return None
    width, bound = int(m.group(1)), m.group(2)[1:]
    if width not in LOOP_SWAR_WIDTHS:
        return None
    if not _int_ty_ok(counter.type) or counter.type.scalar_bits != width:
        return None
    loop_names = {i.dst for i in body if i.dst} | {p.dst for p in phis}
    if bound in loop_names:
        return None
    loop_blocks = (h, latch, exit_b)
    bound_def = any(i.dst == bound for b in func.blocks
                    if b not in loop_blocks for i in b.insts)
    if not bound_def and bound not in {n for n, _t in func.params if n}:
        return None
    d = next((i for i in body if i.dst == vname), None)
    if d is None or d.op != "add":
        return None
    dm = re.match(r"^%[\w.$]+\s*=\s*add(?:\s+(?:nuw|nsw))*\s+i(\d+)\s+"
                  r"(%[\w.$]+|-?\d+)\s*,\s*(%[\w.$]+|-?\d+)\s*$",
                  d.text.split(";")[0].strip())
    if not dm or int(dm.group(1)) != width:
        return None
    o1, o2 = dm.group(2), dm.group(3)
    if o1 == "%" + counter.dst or o2 == "%" + counter.dst:
        return None
    if o1 == "%" + other.dst:
        c_lit = o2
    elif o2 == "%" + other.dst:
        c_lit = o1
    else:
        return None
    if not re.match(r"^-?\d+$", c_lit):
        return None
    acc0 = v_pre
    if acc0.startswith("%") and acc0[1:] in loop_names:
        return None
    if _sym_loop_uses_outside(func, (h, latch, exit_b),
                              loop_names | {bound}):
        return None
    used = set(re.findall(r"%([\w.$]+)",
                          " ".join(i.text for b in func.blocks
                                   for i in b.insts)))
    res = _loop_fresh("acc.lin", ("", "m"), used)
    return {"kind": "linear_acc", "_func": func, "h": h, "latch": latch,
            "exit_b": exit_b,
            "exit_pure": exit_pure, "counter": counter, "other": other,
            "width": width, "bound": bound, "c": int(c_lit), "acc0": acc0,
            "res": res, "first": h.insts[0].line_first,
            "last": exit_b.insts[-1].line_last}


def _kernighan_scan(func, blocks, h):
    """Boucle de Kernighan (popcount) à entrée symbolique — None ou dict."""
    shp = _sym_loop_shape(func, blocks, h)
    if shp is None:
        return None
    phis, body, cond, ext_pre, latch, exit_b, exit_pure = shp
    pr = _sym_phi_pair(phis, body, ext_pre, latch)
    if pr is None:
        return None
    _counter, _inc, (xphi, v_pre, _vname) = pr
    width = xphi.type.scalar_bits if _int_ty_ok(xphi.type) else None
    if width not in LOOP_SWAR_WIDTHS:
        return None
    icmp = next((i for i in body if i.dst == cond and i.op == "icmp"), None)
    if icmp is None:
        return None
    m = re.match(r"^%[\w.$]+\s*=\s*icmp\s+ne\s+i(\d+)\s+%"
                 + re.escape(xphi.dst) + r"\s*,\s*0\s*$",
                 icmp.text.split(";")[0].strip())
    if not m or int(m.group(1)) != width:
        return None
    body_defs = {i.dst: i for i in body if i.dst}
    for dst in (v_pre[1:],) if v_pre.startswith("%") else ():
        if dst in body_defs or dst in {p.dst for p in phis}:
            return None
    cnt = next((p for p in phis if p is not xphi), None)
    if cnt is None:
        return None
    if not _int_ty_ok(cnt.type):
        return None
    cnt_incs = _phi_incoming(cnt)
    cnt0 = next((v.strip() for v, lab in cnt_incs
                 if lab == ext_pre.label), None)
    if cnt0 != "0":
        return None
    xe = re.escape(xphi.dst)
    t = next((i for i in body if i.op in ("add", "sub") and re.match(
        rf"^%[\w.$]+\s*=\s*(?:add\s+i{width}\s+%{xe}\s*,\s*-1"
        rf"|sub\s+i{width}\s+%{xe}\s*,\s*1)$",
        i.text.split(";")[0].strip())), None)
    xv = None
    if t is not None:
        te = re.escape(t.dst)
        xv = next((i for i in body if i.op == "and" and re.match(
            rf"^%[\w.$]+\s*=\s*and\s+i{width}\s+"
            rf"(%{xe}\s*,\s*%{te}|%{te}\s*,\s*%{xe})$",
            i.text.split(";")[0].strip())), None)
    cv = next((i for i in body if i.op == "add" and re.match(
        r"^%[\w.$]+\s*=\s*add\s+i(?:8|16|32|64|128)\s+%"
        + re.escape(cnt.dst) + r"\s*,\s*1\s*$",
        i.text.split(";")[0].strip())), None)
    if t is None or xv is None or cv is None:
        return None
    body_defs = {i.dst for i in body if i.dst}
    if body_defs != {t.dst, xv.dst, cv.dst, cond}:
        return None
    if _sym_loop_uses_outside(func, (h, latch, exit_b),
                              body_defs | {cnt.dst, xphi.dst}):
        return None
    used = set(re.findall(r"%([\w.$]+)",
                          " ".join(i.text for b in func.blocks
                                   for i in b.insts)))
    res = _loop_fresh(xphi.dst + ".pc",
                      ("", "1", "2", "3", "4", "5", "6", "7", "8", "9",
                       "a", "b"), used)
    return {"kind": "kernighan", "_func": func, "h": h, "latch": latch,
            "exit_b": exit_b,
            "exit_pure": exit_pure, "x": xphi, "cnt": cnt, "width": width,
            "x0": v_pre, "res": res, "first": h.insts[0].line_first,
            "last": exit_b.insts[-1].line_last}


def _swar_popcount64_lines(x, res, indent="  "):
    lines = []
    popcounts = []
    for i in range(8):
        byte = f"{res}.b{i}"
        if i == 0:
            lines.append(f"{indent}%{byte} = and i64 {x}, 0xFF")
        else:
            lines.append(f"{indent}%{byte}.shift = lshr i64 {x}, {8 * i}")
            lines.append(f"{indent}%{byte} = and i64 %{byte}.shift, 0xFF")
        lines.append(f"{indent}%{res}.s{i}1 = lshr i64 %{byte}, 1")
        lines.append(f"{indent}%{res}.s{i}2 = and i64 %{res}.s{i}1, 0x55")
        lines.append(f"{indent}%{res}.s{i}3 = sub i64 %{byte}, %{res}.s{i}2")
        lines.append(f"{indent}%{res}.s{i}4 = and i64 %{res}.s{i}3, 0x33")
        lines.append(f"{indent}%{res}.s{i}5 = lshr i64 %{res}.s{i}3, 2")
        lines.append(f"{indent}%{res}.s{i}6 = and i64 %{res}.s{i}5, 0x33")
        lines.append(f"{indent}%{res}.s{i}7 = add i64 %{res}.s{i}4, %{res}.s{i}6")
        lines.append(f"{indent}%{res}.s{i}8 = lshr i64 %{res}.s{i}7, 4")
        lines.append(f"{indent}%{res}.s{i}9 = add i64 %{res}.s{i}7, %{res}.s{i}8")
        lines.append(f"{indent}%{res}.p{i} = and i64 %{res}.s{i}9, 0x0F")
        popcounts.append(f"%{res}.p{i}")
    acc = popcounts[0]
    for i in range(1, 8):
        dst = res if i == 7 else f"{res}.sum{i}"
        lines.append(f"{indent}%{dst} = add i64 {acc}, {popcounts[i]}")
        acc = f"%{dst}"
    return lines


def _swar_popcount_lines(x, width, res, indent="  "):
    """Chaîne SWAR pure (add/sub/and/lshr/mul, zéro call) calculant
    popcount(x) — noyau prouvé par bv_decide (certify_loop_idiom)."""
    if width == 64:
        return _swar_popcount64_lines(x, res, indent=indent)
    f = f"i{width}"
    m55 = _hexc(0x5555, width // 4)
    m33 = _hexc(0x3333, width // 4)
    m0f = _hexc(0x0F0F, width // 4)
    mmul = _hexc(0x0101, width // 4)
    sh = width - 8
    L = []
    L.append(f"{indent}%{res}1 = lshr {f} {x}, 1")
    L.append(f"{indent}%{res}2 = and {f} %{res}1, {m55}")
    L.append(f"{indent}%{res}3 = sub {f} {x}, %{res}2")
    L.append(f"{indent}%{res}4 = and {f} %{res}3, {m33}")
    L.append(f"{indent}%{res}5 = lshr {f} %{res}3, 2")
    L.append(f"{indent}%{res}6 = and {f} %{res}5, {m33}")
    L.append(f"{indent}%{res}7 = add {f} %{res}4, %{res}6")
    L.append(f"{indent}%{res}8 = lshr {f} %{res}7, 4")
    L.append(f"{indent}%{res}9 = add {f} %{res}7, %{res}8")
    L.append(f"{indent}%{res}a = and {f} %{res}9, {m0f}")
    L.append(f"{indent}%{res}b = mul {f} %{res}a, {mmul}")
    L.append(f"{indent}%{res} = lshr {f} %{res}b, {sh}")
    return L


def _hexc(rep, half_words):
    """Constante SWAR : motif 16 bits `rep` répété sur la largeur —
    0x5555… (64 bits → 16 chiffres hex)."""
    n = max(1, half_words // 4)
    return "0x" + (("%04X" % rep) * n)


def symbolic_loop_segments(func):
    """0.5.1 Phase 2 — segments fermés des boucles symboliques d'une
    fonction (accumulation linéaire, Kernighan). Chaque segment porte les
    lignes de REMPLACEMENT (formule O(1) / chaîne SWAR pure + code de
    sortie substitué), la zone textuelle couverte et le nom de retour.
    Aucune décision de preuve ici : la réécriture n'est appliquée par
    `loop_idiom_pass` que sous certificat Lean 4."""
    blocks = {b.label: b for b in func.blocks}
    segs = []
    for h in func.blocks:
        for scan in (_linear_acc_scan(func, blocks, h),
                     _kernighan_scan(func, blocks, h)):
            if scan is None:
                continue
            seg = _sym_loop_segment(scan)
            if seg is not None:
                segs.append(seg)
    return segs


def _sym_loop_exit_lines(scan):
    """Code de sortie : les defs de phis sont substituées par leurs valeurs
    finales (compteur → N, accumulateur → formule, x → 0, count → popcount)."""
    out = []
    if scan["kind"] == "linear_acc":
        sub = {scan["counter"].dst: scan["bound"],
               scan["other"].dst: "%" + scan["res"]}
    else:
        sub = {scan["x"].dst: "0", scan["cnt"].dst: "%" + scan["res"]}
    for i in scan["exit_pure"]:
        ln = "  " + i.text
        for name, val in sub.items():
            ln = _subst_reg(ln, name, val)
        out.append(ln)
    ret = scan["exit_b"].insts[-1]
    ln = "  " + ret.text
    for name, val in sub.items():
        ln = _subst_reg(ln, name, val)
    out.append(ln)
    return out


def _sym_loop_segment(scan):
    """Construit le segment de remplacement — None si la zone n'est pas
    contiguë (bloc étranger dans le span)."""
    indent = "  "
    if scan["kind"] == "linear_acc":
        w = scan["width"]
        lines = [f"{indent}%{scan['res']}m = mul i{w} %{scan['bound']}, "
                 f"{scan['c']}",
                 f"{indent}%{scan['res']} = add i{w} {scan['acc0']}, "
                 f"%{scan['res']}m"]
    else:
        lines = _swar_popcount_lines(scan["x0"], scan["width"],
                                     scan["res"], indent=indent)
    lines += _sym_loop_exit_lines(scan)
    first, last = scan["first"], scan["last"]
    if first is None or last is None or last < first:
        return None
    if not _zone_exclusive(scan["_func"],
                           (scan["h"], scan["latch"], scan["exit_b"]),
                           first, last):
        return None
    ret_name = None
    m = re.match(r"^ret\s+\S+\s+%([\w.$]+)\s*$",
                 lines[-1].split(";")[0].strip())
    if m and m.group(1) != (scan["x"].dst if scan["kind"] == "kernighan"
                            else scan["other"].dst):
        ret_name = m.group(1)
    return {"lines": lines, "kind": "loop_" + scan["kind"],
            "first_line": first, "last_line": last, "ret_name": ret_name,
            "cert": ("linear_acc", scan["width"]) if
            scan["kind"] == "linear_acc" else ("kernighan", scan["width"])}


_LEAN_LOOP_MEMO = {}


def _linear_acc_lean_code(width):
    """Certificat Lean 4 de l'accumulation linéaire : linacc N acc0 C =
    acc0 + N*C (récurrence sur N, transfert toNat + omega — cœur Lean
    seul, compile avec ou sans header BVDecide)."""
    return f"""def linacc (N : Nat) (acc C : BitVec {width}) : BitVec {width} :=
  match N with
  | 0 => acc
  | n + 1 => linacc n (acc + C) C

theorem linacc_toNat (N : Nat) (acc C : BitVec {width}) :
    (linacc N acc C).toNat = (acc.toNat + N * C.toNat) % 2^{width} := by
  induction N generalizing acc with
  | zero =>
    have hlt : acc.toNat < 2^{width} := acc.isLt
    simp only [linacc, Nat.zero_mul, Nat.add_zero]
    omega
  | succ n ih =>
    simp only [linacc]
    rw [ih (acc + C), BitVec.toNat_add, Nat.add_mul, Nat.one_mul]
    omega

theorem linear_acc_{width} (N : Nat) (acc0 C : BitVec {width}) :
    linacc N acc0 C = acc0 + (BitVec.ofNat {width} (N * C.toNat)) := by
  apply BitVec.eq_of_toNat_eq
  rw [linacc_toNat, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

#print axioms linear_acc_{width}
"""


def _kernighan_swar64_lean_code():
    return """def aegis_swar8 (x : BitVec 8) : BitVec 8 :=
  let v1 := (x >>> 1) &&& (0x55 : BitVec 8)
  let v2 := x - v1
  let v3 := (v2 &&& (0x33 : BitVec 8)) + ((v2 >>> 2) &&& (0x33 : BitVec 8))
  (v3 + (v3 >>> 4)) &&& (0x0F : BitVec 8)

def aegis_bit_sum8 (x : BitVec 8) : BitVec 8 :=
  (BitVec.zeroExtend 8 (BitVec.extractLsb' 0 1 x)) +
  (BitVec.zeroExtend 8 (BitVec.extractLsb' 1 1 x)) +
  (BitVec.zeroExtend 8 (BitVec.extractLsb' 2 1 x)) +
  (BitVec.zeroExtend 8 (BitVec.extractLsb' 3 1 x)) +
  (BitVec.zeroExtend 8 (BitVec.extractLsb' 4 1 x)) +
  (BitVec.zeroExtend 8 (BitVec.extractLsb' 5 1 x)) +
  (BitVec.zeroExtend 8 (BitVec.extractLsb' 6 1 x)) +
  (BitVec.zeroExtend 8 (BitVec.extractLsb' 7 1 x))

theorem kernighan_swar_8 (x : BitVec 8) : aegis_swar8 x = aegis_bit_sum8 x := by
  dsimp [aegis_swar8, aegis_bit_sum8]
  bv_decide

#print axioms kernighan_swar_8

def aegis_swar8_64 (x : BitVec 64) : BitVec 64 :=
  let v1 := (x >>> 1) &&& (0x55 : BitVec 64)
  let v2 := x - v1
  let v3 := (v2 &&& (0x33 : BitVec 64)) + ((v2 >>> 2) &&& (0x33 : BitVec 64))
  (v3 + (v3 >>> 4)) &&& (0x0F : BitVec 64)

theorem kernighan_swar8_lift_64 (x : BitVec 8) :
    aegis_swar8_64 (BitVec.zeroExtend 64 x) =
      BitVec.zeroExtend 64 (aegis_swar8 x) := by
  dsimp [aegis_swar8_64, aegis_swar8]
  bv_decide

theorem kernighan_swar8_64 (x : BitVec 8) :
    aegis_swar8_64 (BitVec.zeroExtend 64 x) =
      BitVec.zeroExtend 64 (aegis_bit_sum8 x) := by
  rw [kernighan_swar8_lift_64, kernighan_swar_8]

#print axioms kernighan_swar8_64

def aegis_swar64_bytes (x : BitVec 64) : BitVec 64 :=
  (aegis_swar8_64 (BitVec.zeroExtend 64 (BitVec.extractLsb' 0 8 x))) +
  (aegis_swar8_64 (BitVec.zeroExtend 64 (BitVec.extractLsb' 8 8 x))) +
  (aegis_swar8_64 (BitVec.zeroExtend 64 (BitVec.extractLsb' 16 8 x))) +
  (aegis_swar8_64 (BitVec.zeroExtend 64 (BitVec.extractLsb' 24 8 x))) +
  (aegis_swar8_64 (BitVec.zeroExtend 64 (BitVec.extractLsb' 32 8 x))) +
  (aegis_swar8_64 (BitVec.zeroExtend 64 (BitVec.extractLsb' 40 8 x))) +
  (aegis_swar8_64 (BitVec.zeroExtend 64 (BitVec.extractLsb' 48 8 x))) +
  (aegis_swar8_64 (BitVec.zeroExtend 64 (BitVec.extractLsb' 56 8 x)))

def aegis_bit_sum64 (x : BitVec 64) : BitVec 64 :=
  (BitVec.zeroExtend 64 (aegis_bit_sum8 (BitVec.extractLsb' 0 8 x))) +
  (BitVec.zeroExtend 64 (aegis_bit_sum8 (BitVec.extractLsb' 8 8 x))) +
  (BitVec.zeroExtend 64 (aegis_bit_sum8 (BitVec.extractLsb' 16 8 x))) +
  (BitVec.zeroExtend 64 (aegis_bit_sum8 (BitVec.extractLsb' 24 8 x))) +
  (BitVec.zeroExtend 64 (aegis_bit_sum8 (BitVec.extractLsb' 32 8 x))) +
  (BitVec.zeroExtend 64 (aegis_bit_sum8 (BitVec.extractLsb' 40 8 x))) +
  (BitVec.zeroExtend 64 (aegis_bit_sum8 (BitVec.extractLsb' 48 8 x))) +
  (BitVec.zeroExtend 64 (aegis_bit_sum8 (BitVec.extractLsb' 56 8 x)))

theorem kernighan_swar_64 (x : BitVec 64) :
    aegis_swar64_bytes x = aegis_bit_sum64 x := by
  have h0 := congrArg BitVec.toNat (kernighan_swar8_64 (BitVec.extractLsb' 0 8 x))
  have h1 := congrArg BitVec.toNat (kernighan_swar8_64 (BitVec.extractLsb' 8 8 x))
  have h2 := congrArg BitVec.toNat (kernighan_swar8_64 (BitVec.extractLsb' 16 8 x))
  have h3 := congrArg BitVec.toNat (kernighan_swar8_64 (BitVec.extractLsb' 24 8 x))
  have h4 := congrArg BitVec.toNat (kernighan_swar8_64 (BitVec.extractLsb' 32 8 x))
  have h5 := congrArg BitVec.toNat (kernighan_swar8_64 (BitVec.extractLsb' 40 8 x))
  have h6 := congrArg BitVec.toNat (kernighan_swar8_64 (BitVec.extractLsb' 48 8 x))
  have h7 := congrArg BitVec.toNat (kernighan_swar8_64 (BitVec.extractLsb' 56 8 x))
  apply BitVec.eq_of_toNat_eq
  dsimp [aegis_swar64_bytes, aegis_bit_sum64]
  simp only [BitVec.toNat_setWidth_of_le (by omega : 8 ≤ 64)] at *
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  all_goals omega

#print axioms kernighan_swar_64
"""


def _kernighan_swar_lean_code(width):
    """Certificat Lean 4 du noyau SWAR du popcount : la chaîne émise est
    exactement la somme des bits de x (bv_decide, 32/64 bits)."""
    if width == 64:
        return _kernighan_swar64_lean_code()
    w = width
    m55, m33, m0f, mmul = (_hexc(0x5555, w // 4), _hexc(0x3333, w // 4),
                           _hexc(0x0F0F, w // 4), _hexc(0x0101, w // 4))
    sh = w - 8
    ref = "(0 : BitVec %d)" % w
    for i in range(w):
        ref = (f"({ref} + (BitVec.zeroExtend {w} "
               f"(BitVec.extractLsb' {i} 1 x)))")
    return f"""theorem kernighan_swar_{w} (x : BitVec {w}) :
    let v1 := (x >>> 1) &&& ({m55} : BitVec {w})
    let v2 := x - v1
    let v3 := (v2 &&& ({m33} : BitVec {w})) + ((v2 >>> 2) &&& ({m33} : BitVec {w}))
    let v4 := (v3 + (v3 >>> 4)) &&& ({m0f} : BitVec {w})
    let v5 := (v4 * ({mmul} : BitVec {w})) >>> {sh}
    v5 = {ref} := by
  bv_decide

#print axioms kernighan_swar_{w}
"""


def loop_idiom_lean(kind, width):
    """Code Lean du certificat d'idiome (kind ∈ {linear_acc, kernighan})."""
    if kind == "linear_acc":
        return _linear_acc_lean_code(width)
    if kind == "kernighan" and width in LOOP_SWAR_WIDTHS:
        return _kernighan_swar_lean_code(width)
    raise ValueError(f"idiome non supporté : {kind}/{width}")


def certify_loop_idiom(kind, width, timeout=300):
    """Prouve (Lean 4) le certificat de l'idiome une seule fois (mémoïsé).
    True seulement si run_lean retourne OK sans sorry ni axiome hors liste
    — sinon False (refus de réécriture, fail-closed)."""
    key = (kind, width)
    if key in _LEAN_LOOP_MEMO:
        return _LEAN_LOOP_MEMO[key]
    ok = False
    try:
        import os
        import tempfile
        from lean_judge import LEAN_HEADER, run_lean
        d = os.path.join(tempfile.gettempdir(), "aegis_loops")
        os.makedirs(d, exist_ok=True)
        path = os.path.join(d, f"loop_{kind}_{width}.lean")
        st, _info, _dt = run_lean(LEAN_HEADER + "\n"
                                  + loop_idiom_lean(kind, width),
                                  path, 0, keep=True, timeout=timeout)
        ok = (st == "OK")
    except Exception:
        ok = False
    _LEAN_LOOP_MEMO[key] = ok
    return ok


def loop_idiom_pass(text, certify=True, verbose=False):
    """Passe 0.5.1 Phase 2 : réduction des boucles symboliques reconnues en
    formule fermée O(1) (accumulation linéaire) ou chaîne SWAR pure
    (Kernighan). FAIL-CLOSED : chaque idiome n'est réécrit que si son
    certificat Lean 4 est prouvé (sans Lean : texte inchangé, rapport
    honnête). Retourne (nouveau_texte, rapport)."""
    report = {"linear_acc": 0, "kernighan": 0, "rejected": 0}
    try:
        mod = parse_module(text)
    except Exception:
        return text, report
    starts = _line_offsets(text)
    nlines = len(starts)
    edits = []
    covered = set()
    for f in mod.functions:
        if f.line_first is None or f.line_last is None:
            continue
        try:
            segs = symbolic_loop_segments(f)
        except Exception:
            segs = []
        for seg in segs:
            kind, w = seg["cert"]
            if certify and not certify_loop_idiom(kind, w):
                report["rejected"] += 1
                if verbose:
                    print(f"    loop_idioms : {kind}/{w} non certifié "
                          f"→ refus")
                continue
            lo, hi = seg["first_line"], seg["last_line"]
            if hi < lo or hi > nlines:
                report["rejected"] += 1
                continue
            span = set(range(lo, hi + 1))
            if span & covered:
                report["rejected"] += 1
                continue
            covered |= span
            s = starts[lo - 1]
            e = starts[hi] if hi < nlines else len(text)
            while e > s and text[e - 1] in "\r\n":
                e -= 1
            zone = text[s:e]
            if ";" in zone or "!" in zone or "\r" in zone:
                report["rejected"] += 1
                continue
            edits.append((s, e, "\n".join(seg["lines"])))
            report[kind] = report.get(kind, 0) + 1
    for s, e, repl in sorted(edits, key=lambda t: -t[0]):
        text = text[:s] + repl + text[e:]
    return text, report
