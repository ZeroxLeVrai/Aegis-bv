"""V21.3 chantier 12 — attributs LLVM et diamants br+phi → select.

SÉMANTIQUE : nsw/nuw/exact/disjoint produisent du POISON en cas de
violation. La réécriture n'est valide QUE sous hypothèse. Le théorème émis
est donc CONDITIONNEL : (h : hypothèse) → cand = targ. Conséquence
fail-closed : tout export C/Rust inconditionnel est REFUSÉ
(emit_simd / emitcode).

0.4.4 — raffinement poison (roadmap 3) : le théorème conditionnel exprime
EXACTEMENT la sémantique de raffinement d'Alive2 — pour toute entrée sans
UB sur le programme SOURCE (les hypothèses h_i, issues des drapeaux de la
spec), le candidat produit la MÊME valeur. Les drapeaux modélisés :
  add/sub nsw|nuw, mul nsw|nuw, shl nsw|nuw, lshr/ashr exact,
  udiv exact, or disjoint, trunc nuw|nsw.
`icmp samesign` (LLVM 19+) : `samesign ult a b` est poison ssi les signes
de a et b diffèrent ; le remplacer par `slt` est un raffinement valide
NON CONDITIONNEL (signes égaux ⇒ égalité exacte ; signes différents ⇒ la
source est poison, tout candidat raffine). Réécrit dans preprocess_ll.

Diamant : uniquement entry → {T,F} → J, deux bras purs (arithmétique
i64 sans effet de bord), un seul phi, aucun autre prédécesseur.
"""
import re

FLAG_RE = re.compile(
    r"^(%[\w.]+\s*=\s*(?:add|sub|mul|shl|lshr|ashr|udiv|urem|or|trunc))\s+"
    r"((?:nsw|nuw|exact|disjoint)(?:\s+(?:nsw|nuw|exact|disjoint))*)"
    r"\s+(i(?:8|16|32|64|128|256)\s+.*|<[^>]+>\s+.*)$")

_LEAN_BIN = {"add": "+", "sub": "-", "mul": "*", "and": "&&&",
             "or": "|||", "xor": "^^^", "shl": "<<<", "lshr": ">>>",
             "ashr": ">>>", "udiv": "/", "urem": "%"}


def _operand_lean(tok, width):
    tok = tok.strip()
    if tok.startswith("%"):
        return tok[1:].strip()
    v = int(tok, 0)
    return f"({v} : BitVec {width})"


def _parse_tail(tail):
    """(type_str, reste) — le type de tête de l'instruction."""
    m = re.match(r"(i(?:8|16|32|64|128|256)|<[^>]+>)\s*(.*)$", tail.strip())
    if not m:
        return None, tail.strip()
    return m.group(1), m.group(2)


def _enrich(h):
    """Complète un hyp brut (dst, op, flags, tail) avec lhs/rhs/res/amt/w2.

    Échoue silencieusement (champs absents) : build_conditional_lean lève
    alors une erreur explicite « drapeau non modélisé » plutôt qu'un
    théorème mal formé (fail-closed).
    """
    try:
        typ, rest = _parse_tail(h["tail"])
        if typ is None:
            return
        w = int(typ.lstrip("i<>") or 0) or None
        h["w"] = w
        if h["op"] == "trunc":
            mt = re.match(r"(%[\w.]+)\s+to\s+i(\d+)", rest)
            if not mt:
                return
            h["lhs"] = mt.group(1).lstrip("%")
            h["w2"] = int(mt.group(2))
            return
        parts = rest.split(",", 1)
        if len(parts) != 2:
            return
        h["lhs"] = _operand_lean(parts[0], w)
        rhs = parts[1].strip()
        h["rhs"] = _operand_lean(rhs, w)
        sym = _LEAN_BIN.get(h["op"])
        if sym:
            h["res"] = f"({h['lhs']} {sym} {h['rhs']})"
        if h["op"] in ("shl", "lshr", "ashr"):
            rt = rhs.strip()
            if not rt.startswith("%"):
                h["amt"] = int(rt, 0)
    except (ValueError, KeyError, IndexError):
        return


def extract_flags(text):
    """(text_sans_flags, hyps) ; hyps = [dict(dst, op, flags, tail, …)].

    0.4.4 : chaque hyp porte en plus lhs/rhs/res (expressions Lean au sens
    du backend BitVec), amt (montant de shift constant) et w2 (largeur
    cible d'un trunc) quand ils sont déterminables."""
    hyps = []
    out = []
    for raw in text.splitlines():
        line = raw.split(";")[0].rstrip()
        m = FLAG_RE.match(line.strip())
        if m:
            head, flags, tail = m.groups()
            dst = head.split("=")[0].strip()
            op = head.split("=")[1].strip()
            h = {"dst": dst.lstrip("%"), "op": op,
                 "flags": flags.split(), "tail": tail}
            _enrich(h)
            hyps.append(h)
            out.append(f"{head} {tail}")
        else:
            out.append(raw)
    return "\n".join(out), hyps


def hyp_lean(h, names):
    """Hypothèse BitVec : nsw/nuw exprimés sans overflow via le bit de signe.

    nsw add : ((x ^ r) & (y ^ r) & sign) = 0
    nuw add : r >= x  (unsigned)
    exact lshr/ashr : (x & ((1<<k)-1)) = 0
    """
    return None  # construit par build_conditional (dépend du contexte)


def build_conditional_lean(name, targ, cand, arity, hyps, width=64):
    """Théorème (h_i : …) → cand = targ, prouvé par bv_decide.

    0.4.4 — raffinement poison : les hypothèses décrivent TOUTE entrée sans
    UB sur la source (hyps_targ) ; la conclusion impose l'égalité exacte du
    candidat (hyps_cand vides ⇒ le candidat ne déclenche jamais de poison
    là où la source en est capable, sémantique Alive2)."""
    from lean_judge import LEAN_HEADER, _validate_name
    _validate_name(name)
    sig = f"(x : BitVec {width})" if arity == 1 else f"(x y : BitVec {width})"
    sign = f"({1 << (width - 1)} : BitVec {width})"
    binders = []
    for i, h in enumerate(hyps):
        op = h["op"]
        flags = h["flags"]
        if "lhs" not in h:
            raise ValueError(f"drapeau non modélisé : {flags} (opérandes "
                             "indéterminables)")
        a = h["lhs"]
        b = h.get("rhs")
        r = h.get("res")
        if "nsw" in flags and op in ("add", "sub", "mul"):
            if r is None:
                raise ValueError(f"drapeau non modélisé : {flags} ({op})")
            binders.append(f"(h{i} : ((({a}) ^^^ ({r})) &&& "
                           f"(({b}) ^^^ ({r})) &&& {sign}) = "
                           f"(0 : BitVec {width}))")
        elif "nuw" in flags and op in ("add", "mul"):
            binders.append(f"(h{i} : ({a}) ≤ ({r}))" if op == "add" else
                           f"(h{i} : (({a}) * ({b})) ≥ ({r}))")
        elif "nuw" in flags and op == "sub":
            binders.append(f"(h{i} : ({b}) ≤ ({a}))")
        elif "nsw" in flags and op == "shl":
            k = h.get("amt")
            if k is None or not 0 <= k < width:
                raise ValueError("shl nsw exige un montant constant < width")
            top = width - k - 1
            ones = (1 << (k + 1)) - 1
            binders.append(f"(h{i} : (({a}) >>> {top}) = (0 : BitVec "
                           f"{width}) ∨ (({a}) >>> {top}) = "
                           f"({ones} : BitVec {width}))")
        elif "nuw" in flags and op == "shl":
            k = h.get("amt")
            if k is None or not 0 < k < width:
                raise ValueError("shl nuw exige un montant constant < width")
            binders.append(f"(h{i} : (({a}) >>> {width - k}) = "
                           f"(0 : BitVec {width}))")
        elif "exact" in flags and op in ("lshr", "ashr"):
            k = h.get("amt", 0)
            mask = (1 << k) - 1
            binders.append(f"(h{i} : (({a}) &&& "
                           f"({mask} : BitVec {width})) = "
                           f"(0 : BitVec {width}))")
        elif "exact" in flags and op == "udiv":
            binders.append(f"(h{i} : (({a}) % ({b})) = (0 : BitVec {width}))")
        elif "disjoint" in flags and op == "or":
            binders.append(f"(h{i} : (({a}) &&& ({b})) = "
                           f"(0 : BitVec {width}))")
        elif op == "trunc" and ("nuw" in flags or "nsw" in flags):
            w2 = h.get("w2")
            if w2 is None or not 0 < w2 < width:
                raise ValueError("trunc nuw/nsw exige une largeur cible "
                                 "valide")
            if "nuw" in flags:
                binders.append(f"(h{i} : (({a}) >>> {w2}) = "
                               f"(0 : BitVec {width}))")
            else:
                top = w2 - 1
                high = ((1 << (width - top)) - 1) << top
                binders.append(f"(h{i} : (({a}) >>> {top}) = "
                               f"(0 : BitVec {width}) ∨ (({a}) >>> {top}) = "
                               f"({high} : BitVec {width}))")
        else:
            raise ValueError(f"drapeau non modélisé : {flags} ({op})")
    bs = (" " + " ".join(binders)) if binders else ""
    call_c = f"{name}_cand x" if arity == 1 else f"{name}_cand x y"
    call_t = f"{name}_targ x" if arity == 1 else f"{name}_targ x y"
    code = (LEAN_HEADER + "\n"
            + f"def {name}_targ {sig} : BitVec {width} := {targ}\n"
            + f"def {name}_cand {sig} : BitVec {width} := {cand}\n"
            + f"theorem {name} {sig}{bs} : {call_c} = {call_t} := by\n"
            + f"  simp only [{name}_cand, {name}_targ] <;> bv_decide\n"
            + f"\n#print axioms {name}\n")
    return code


_SAMESIGN_RE = re.compile(
    r"(icmp\s+)samesign\s+(ult|ule|ugt|uge)\s+")


def rewrite_samesign(text):
    """`icmp samesign uXX` → `icmp sXX` : raffinement valide INCONDITIONNEL.

    samesign ult a b est poison ssi sign(a) ≠ sign(b) ; quand les signes
    sont égaux, samesign ult ≡ slt. Quand les signes diffèrent, la source
    est poison ⇒ TOUT candidat la raffine. Donc slt raffine toujours
    samesign ult (idem ule→sle, ugt→sgt, uge→sge)."""
    n = 0

    def sub(m):
        nonlocal n
        n += 1
        signed = {"ult": "slt", "ule": "sle", "ugt": "sgt", "uge": "sge"}
        return f"{m.group(1)}{signed[m.group(2)]} "

    return _SAMESIGN_RE.sub(sub, text), n


_DIAMOND = re.compile(
    r"br\s+i1\s+%([\w.]+)\s*,\s*label\s+%([\w.]+)\s*,\s*label\s+%([\w.]+)")


def rewrite_diamonds(text):
    """Diamant pur → select. Refus explicite si un effet de bord apparaît."""
    if "phi" not in text or "br " not in text:
        return text, 0
    # sous-ensemble volontairement étroit : un seul diamant par fonction,
    # bras d'une instruction, jointure à un phi unique.
    pat = re.compile(
        r"br\s+i1\s+%([\w.]+),\s*label\s+%(\w+),\s*label\s+%(\w+)\s*\n"
        r"\s*\2:\s*\n\s*%(\w+)\s*=\s*([a-z]+)\s+i64\s+([^,\n]+),\s*([^\n]+)\n"
        r"\s*br\s+label\s+%(\w+)\s*\n"
        r"\s*\3:\s*\n\s*%(\w+)\s*=\s*([a-z]+)\s+i64\s+([^,\n]+),\s*([^\n]+)\n"
        r"\s*br\s+label\s+%\8\s*\n"
        r"\s*\8:\s*\n\s*%(\w+)\s*=\s*phi\s+i64\s*"
        r"\[\s*%\4\s*,\s*%\2\s*\]\s*,\s*\[\s*%\9\s*,\s*%\3\s*\]")
    n = 0

    def sub(m):
        nonlocal n
        cond, _T, _F, ta, top, t1, t2, _J, fa, fop, f1, f2, dst = m.groups()
        bad = ("call", "load", "store", "invoke", "alloca")
        if any(b in top or b in fop for b in bad):
            return m.group(0)
        n += 1
        return (f"%{ta} = {top} i64 {t1}, {t2}\n"
                f"  %{fa} = {fop} i64 {f1}, {f2}\n"
                f"  %{dst} = select i1 %{cond}, i64 %{ta}, i64 %{fa}")

    return pat.sub(sub, text), n


def preprocess_ll(text):
    """Point d'entrée unique : diamants puis samesign puis drapeaux.

    0.4.4 : le compteur retourné couvre les réécritures de diamants ET de
    `icmp samesign` (raffinement inconditionnel, cf. rewrite_samesign).
    Opt-in côté frontend (AEGIS_LLVM_FLAGS=1)."""
    text, nd = rewrite_diamonds(text)
    text, ns = rewrite_samesign(text)
    text, hyps = extract_flags(text)
    return text, hyps, nd + ns
