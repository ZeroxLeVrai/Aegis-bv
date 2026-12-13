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
    binders = []
    for i, h in enumerate(hyps):
        binders.append(f"(h{i} : {_no_poison_prop(h, width)})")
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


def certify_conditional(name, targ, cand, arity, hyps, width=64, timeout=60):
    """Émet puis EXÉCUTE le théorème conditionnel (h_i : pas d'overflow /
    pas de poison) → cand = targ. (status, info, dt) — fail-closed : OK
    seulement si Lean prouve sans sorry et l'audit d'axiomes passe."""
    from lean_judge import run_lean
    code = build_conditional_lean(name, targ, cand, arity, hyps, width=width)
    return run_lean(code, name + ".lean", arity=arity, timeout=timeout)


def build_overflow_hypotheses_lean(name, width=64):
    """0.4.6 — prédicats d'overflow EXPLICITES et leurs équivalences.

    LLVM garantit `add nuw` (pas de débordement NON signé) et `add nsw`
    (pas de débordement SIGNÉ). Ce certificat Lean prouve, pour chaque
    prédicat, l'ÉQUIVALENCE entre la forme sémantique LLVM et la forme
    bit-à-bit du juge :

      uadd_over x y : (x + y) <u x
        ⟺ bit de poids fort de la RETENUE
        ((x &&& y) ||| (((x ^^^ y) &&& (x + y)) ^^^ (x ^^^ y)))
        (identité maj(a,b,c_in) ; (x+y)-x se réduit à y — FAUX, contre-
        exemple Lean x=2^63+2, y=2^63−1, corrigé en CI) ;
      sadd_over x y : (x ≥s 0 ∧ y ≥s 0 ∧ x+y <s 0) ∨
                      (x <s 0 ∧ y <s 0 ∧ x+y ≥s 0)
        ⟺ ((x ^^^ (x+y)) &&& (y ^^^ (x+y)) &&& 2^(w-1)) >>> (w-1) = 1
                                                           (wrap signé).

    Formes : égalités BitVec + Bool (==, &&, || — territoire du juge
    poison, primitives déjà prouvées par bv_decide dans ce dépôt : `<`,
    `>>>`, `^^^`, `&&&`) ; jamais `↔` Prop. Fail-closed : run_lean fait
    foi."""
    from lean_judge import LEAN_HEADER, _validate_name
    _validate_name(name)
    w = width
    one = f"(1 : BitVec {w})"
    zero = f"(0 : BitVec {w})"
    top = f"({1 << (w - 1)} : BitVec {w})"
    msb = f">>> {w - 1}"
    # Prédicats signés en Bool : <s 0 ⟺ MSB = 1 ; ≥s 0 ⟺ MSB = 0.
    x_ge0 = f"((x {msb}) == {zero})"
    y_ge0 = f"((y {msb}) == {zero})"
    x_lt0 = f"((x {msb}) == {one})"
    y_lt0 = f"((y {msb}) == {one})"
    s_lt0 = f"(((x + y) {msb}) == {one})"
    s_ge0 = f"(((x + y) {msb}) == {zero})"
    sadd = (f"({x_ge0} && {y_ge0} && {s_lt0}) || "
            f"({x_lt0} && {y_lt0} && {s_ge0})")
    code = (LEAN_HEADER + "\n"
            + f"theorem {name}_uadd (x y : BitVec {w}) :\n"
            + f"    (if (x + y) < x then {one} else {zero}) =\n"
            + f"    (if (((x &&& y) ||| (((x ^^^ y) &&& (x + y)) "
            + f"^^^ (x ^^^ y))) {msb}) == {one} then {one} "
            + f"else {zero}) := by\n"
            + f"  bv_decide\n"
            + f"theorem {name}_sadd (x y : BitVec {w}) :\n"
            + f"    (if {sadd} then {one} else {zero}) =\n"
            + f"    (if (((x ^^^ (x + y)) &&& (y ^^^ (x + y)) &&& {top}) "
            + f"{msb}) == {one} then {one} else {zero}) := by\n"
            + f"  bv_decide\n"
            + f"\n#print axioms {name}_uadd\n#print axioms {name}_sadd\n")
    return code


def certify_overflow_hypotheses(name, width=64, timeout=60):
    """Prouve les équivalences des prédicats d'overflow (fail-closed)."""
    from lean_judge import run_lean
    code = build_overflow_hypotheses_lean(name, width=width)
    return run_lean(code, name + ".lean", arity=0, timeout=timeout)


_SAMESIGN_RE = re.compile(
    r"(icmp\s+)samesign\s+(ult|ule|ugt|uge)\s+")


def _no_poison_prop(h, width):
    """Prop Lean « PAS de poison pour cette instruction » (forme positive,
    identique aux binders de build_conditional_lean). Lève ValueError si
    non modélisable (fail-closed)."""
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
        sign = f"({1 << (width - 1)} : BitVec {width})"
        return (f"((({a}) ^^^ ({r})) &&& (({b}) ^^^ ({r})) &&& "
                f"{sign}) = (0 : BitVec {width})")
    if "nuw" in flags and op == "add":
        return f"({a}) ≤ ({r})"
    if "nuw" in flags and op == "sub":
        return f"({b}) ≤ ({a})"
    if "nuw" in flags and op == "mul":
        return f"(({a}) * ({b})) ≥ ({r})"
    if op == "shl" and "nsw" in flags:
        k = h.get("amt")
        if k is None or not 0 <= k < width:
            raise ValueError("shl nsw exige un montant constant < width")
        top = width - k - 1
        ones = (1 << (k + 1)) - 1
        return (f"((({a}) >>> {top}) = (0 : BitVec {width}) ∨ "
                f"(({a}) >>> {top}) = ({ones} : BitVec {width}))")
    if op == "shl" and "nuw" in flags:
        k = h.get("amt")
        if k is None or not 0 < k < width:
            raise ValueError("shl nuw exige un montant constant < width")
        return f"(({a}) >>> {width - k}) = (0 : BitVec {width})"
    if "exact" in flags and op in ("lshr", "ashr"):
        k = h.get("amt", 0)
        mask = (1 << k) - 1
        return (f"(({a}) &&& ({mask} : BitVec {width})) = "
                f"(0 : BitVec {width})")
    if "exact" in flags and op == "udiv":
        return f"(({a}) % ({b})) = (0 : BitVec {width})"
    if "disjoint" in flags and op == "or":
        return f"(({a}) &&& ({b})) = (0 : BitVec {width})"
    if op == "trunc" and ("nuw" in flags or "nsw" in flags):
        w2 = h.get("w2")
        if w2 is None or not 0 < w2 < width:
            raise ValueError("trunc nuw/nsw exige une largeur cible valide")
        if "nuw" in flags:
            return f"(({a}) >>> {w2}) = (0 : BitVec {width})"
        top = w2 - 1
        high = ((1 << (width - top)) - 1) << top
        return (f"((({a}) >>> {top}) = (0 : BitVec {width}) ∨ "
                f"(({a}) >>> {top}) = ({high} : BitVec {width}))")
    raise ValueError(f"drapeau non modélisé : {flags} ({op})")


def poison_cond_lean(h, width):
    """Condition de POISON (expression BOOL Lean, calculable) d'une
    instruction à drapeaux — sémantique LLVM exacte. Retourne None si non
    modélisable (fail-closed : l'appelant lève plutôt que d'émettre un
    théorème mal typé). Connectifs Bool uniquement (==, !=, &&, ||, !) :
    l'expression alimente la composante poison d'une paire (val, poison)."""
    op = h["op"]
    flags = h["flags"]
    if "lhs" not in h:
        return None
    a = h["lhs"]
    b = h.get("rhs")
    r = h.get("res")
    zero = f"(0 : BitVec {width})"
    one = f"(1 : BitVec {width})"
    top = f"({1 << (width - 1)} : BitVec {width})"

    def ult(x_, y_):
        """x < y non signé, forme Bool : bit de poids fort de (x - y)."""
        return f"((({x_}) - ({y_})) >>> {width - 1}) == {one}"

    try:
        if "nsw" in flags and op in ("add", "sub", "mul") and r:
            return (f"((({a}) ^^^ ({r})) &&& (({b}) ^^^ ({r})) &&& "
                    f"{top}) != {zero}")
        if "nuw" in flags and op == "add" and r:
            return ult(r, a)
        if "nuw" in flags and op == "sub":
            return ult(a, b)
        if "nuw" in flags and op == "mul" and r:
            return (f"((({a}) != {zero}) && (((({r}) / ({a})) != "
                    f"({b})) || (((({r}) / ({b})) != ({a})) && "
                    f"(({b}) != {zero}))))")
        if op == "shl" and ("nsw" in flags or "nuw" in flags):
            k = h.get("amt")
            if k is None or not 0 <= k < width:
                return None
            if "nsw" in flags:
                t = width - k - 1
                ones = (1 << (k + 1)) - 1
                return (f"(! (((({a}) >>> {t}) == {zero}) || "
                        f"(({a}) >>> {t}) == ({ones} : BitVec "
                        f"{width})))")
            return f"((({a}) >>> {width - k}) != {zero})"
        if "exact" in flags and op in ("lshr", "ashr"):
            k = h.get("amt", 0)
            mask = (1 << k) - 1
            return f"((({a}) &&& ({mask} : BitVec {width})) != {zero})"
        if "exact" in flags and op == "udiv":
            return f"((({a}) % ({b})) != {zero})"
        if "disjoint" in flags and op == "or":
            return f"((({a}) &&& ({b})) != {zero})"
        if op == "trunc" and ("nuw" in flags or "nsw" in flags):
            w2 = h.get("w2")
            if w2 is None or not 0 < w2 < width:
                return None
            if "nuw" in flags:
                return f"((({a}) >>> {w2}) != {zero})"
            t = w2 - 1
            ones = (1 << (width - t)) - 1
            return (f"(! (((({a}) >>> {t}) == {zero}) || "
                    f"(({a}) >>> {t}) == ({ones} : BitVec "
                    f"{width})))")
    except (KeyError, ValueError, TypeError):
        return None
    return None


def build_poison_refinement_lean(name, targ, cand, arity, hyps, width=64):
    """Théorème de raffinement Alive2 en sémantique (val, poison).

    Chaque registre LLVM est une paire `(BitVec w × Bool)` ; le théorème
    exprime : pour toute entrée où la source n'est PAS poison (les
    hypothèses h_i — formes positives issues des drapeaux de la spec,
    hyps_targ), le candidat n'est pas poison non plus (hyps_cand vides :
    aucun drapeau dans le code réécrit) et produit la MÊME valeur :

      (h_i : ¬ poison_i) → ((cand x).2 = false ∧ (cand x).1 = (targ x).1)

    C'est la définition exacte du raffinement d'Alive2, prouvée par
    bv_decide — sans Z3 ni C++."""
    from lean_judge import LEAN_HEADER, _validate_name
    _validate_name(name)
    sig = f"(x : BitVec {width})" if arity == 1 else f"(x y : BitVec {width})"
    args = "x" if arity == 1 else "x y"
    conds_prop = []
    conds_bool = []
    for h in hyps:
        conds_prop.append(_no_poison_prop(h, width))
        c = poison_cond_lean(h, width)
        if c is None:
            raise ValueError(f"drapeau non modélisé : {h.get('flags')} "
                             f"({h.get('op')}) — condition de poison "
                             "indéterminable")
        conds_bool.append(c)
    targ_poison = " || ".join(f"({c})" for c in conds_bool) \
        if conds_bool else "false"
    binders = "".join(f" (h{i} : {p})" for i, p in enumerate(conds_prop))
    code = (LEAN_HEADER + "\n"
            + f"def {name}_targ {sig} : BitVec {width} × Bool := "
              f"⟨{targ}, {targ_poison}⟩\n"
            + f"def {name}_cand {sig} : BitVec {width} × Bool := "
              f"⟨{cand}, false⟩\n"
            + f"theorem {name} {sig}{binders} :\n"
            + f"    ({name}_cand {args}).2 = false ∧ "
              f"({name}_cand {args}).1 = ({name}_targ {args}).1 := by\n"
            + f"  refine ⟨rfl, ?_⟩\n"
            + f"  simp only [{name}_cand, {name}_targ] <;> bv_decide\n"
            + f"\n#print axioms {name}\n")
    return code


def certify_poison_refinement(name, targ, cand, arity, hyps, width=64,
                              timeout=60):
    """Émet puis EXÉCUTE le théorème de raffinement poison (fail-closed :
    le statut de run_lean fait foi — OK seulement si Lean prouve sans
    sorry). Retourne (status, info, dt)."""
    from lean_judge import run_lean
    code = build_poison_refinement_lean(name, targ, cand, arity, hyps,
                                        width=width)
    return run_lean(code, name + ".lean", arity=arity, timeout=timeout)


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
