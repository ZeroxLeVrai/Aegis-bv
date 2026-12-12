"""V21.3 chantier 12 — attributs LLVM et diamants br+phi → select.

SÉMANTIQUE : nsw/nuw/exact produisent du POISON en cas de violation. La
réécriture n'est valide QUE sous hypothèse. Le théorème émis est donc
CONDITIONNEL : (h : hypothèse) → cand = targ. Conséquence fail-closed :
tout export C/Rust inconditionnel est REFUSÉ (emit_simd / emitcode).

Diamant : uniquement entry → {T,F} → J, deux bras purs (arithmétique
i64 sans effet de bord), un seul phi, aucun autre prédécesseur.
"""
import re

FLAG_RE = re.compile(
    r"^(%[\w.]+\s*=\s*(?:add|sub|mul|shl|lshr|ashr|udiv|urem))\s+"
    r"((?:nsw|nuw|exact|disjoint)(?:\s+(?:nsw|nuw|exact|disjoint))*)"
    r"\s+(i(?:8|16|32|64|128|256)\s+.*|<[^>]+>\s+.*)$")


def extract_flags(text):
    """(text_sans_flags, hyps) ; hyps = [(dst, op, flags, operands)]."""
    hyps = []
    out = []
    for raw in text.splitlines():
        line = raw.split(";")[0].rstrip()
        m = FLAG_RE.match(line.strip())
        if m:
            head, flags, tail = m.groups()
            dst = head.split("=")[0].strip()
            op = head.split("=")[1].strip()
            hyps.append({"dst": dst.lstrip("%"), "op": op,
                         "flags": flags.split(), "tail": tail})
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
    """Théorème (h_i : …) → cand = targ, prouvé par bv_decide."""
    from lean_judge import LEAN_HEADER, _validate_name
    _validate_name(name)
    sig = f"(x : BitVec {width})" if arity == 1 else f"(x y : BitVec {width})"
    sign = f"({1 << (width - 1)} : BitVec {width})"
    binders = []
    for i, h in enumerate(hyps):
        a, b = h["lhs"], h["rhs"]
        r = h["res"]
        if "nsw" in h["flags"] and h["op"] in ("add", "sub"):
            binders.append(f"(h{i} : ((({a}) ^^^ ({r})) &&& "
                           f"(({b}) ^^^ ({r})) &&& {sign}) = "
                           f"(0 : BitVec {width}))")
        elif "nuw" in h["flags"] and h["op"] == "add":
            binders.append(f"(h{i} : ({a}) ≤ ({r}))")
        elif "nuw" in h["flags"] and h["op"] == "sub":
            binders.append(f"(h{i} : ({b}) ≤ ({a}))")
        elif "exact" in h["flags"]:
            k = h.get("amt", 0)
            mask = (1 << k) - 1
            binders.append(f"(h{i} : (({a}) &&& "
                           f"({mask} : BitVec {width})) = "
                           f"(0 : BitVec {width}))")
        else:
            raise ValueError(f"drapeau non modélisé : {h['flags']}")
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
        r"\s*br\s+label\s+%\7\s*\n"
        r"\s*\7:\s*\n\s*%(\w+)\s*=\s*phi\s+i64\s*"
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
    """Point d'entrée unique : diamants puis drapeaux. Opt-in côté frontend."""
    text, nd = rewrite_diamonds(text)
    text, hyps = extract_flags(text)
    return text, hyps, nd
