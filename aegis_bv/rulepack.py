"""V21.3 chantier 14 — mining autonome + export InstCombine / ISLE.

Mining : familles de specs engendrées ALGORITHMIQUEMENT (aucune table par
nom), optimisées puis PROUVÉES par le pipeline ; seules les règles
LEAN_OK sont enregistrées (egraph.record_rule).

Export : uniquement des règles dont proof_status == LEAN_OK. Le périmètre
de largeur prouvée devient un GARDE explicite dans le motif émis. Les
fichiers produits sont des TEMPLATES à revue humaine : ils ne sont pas
intégrés automatiquement à un compilateur.
"""
import itertools
import json
import os

BITWISE = ("and", "or", "xor")


def gen_specs(max_ops=3, arity=2):
    """Énumère des arbres bit-à-bit sur x/y et constantes 0/1/masque."""
    consts = [0, 1]
    n_base = arity + len(consts)
    leaves = list(range(n_base))
    for n in range(1, max_ops + 1):
        for ops in itertools.product(BITWISE, repeat=n):
            for picks in itertools.product(leaves, repeat=2 * n):
                prog = []
                avail = list(leaves)
                ok = True
                for i, op in enumerate(ops):
                    r1, r2 = picks[2 * i], picks[2 * i + 1]
                    if r1 not in avail or r2 not in avail:
                        ok = False
                        break
                    prog.append((op, r1, r2, 0, 0))
                    avail.append(n_base + i)
                if ok and prog:
                    yield prog, list(consts), arity


def mine(budget_specs=64, max_ops=2, arity=2, width=64, verbose=False):
    """Découverte + preuve. Retourne la liste des règles réellement prouvées."""
    from pipeline import optimize
    proved = []
    for i, (prog, consts, n) in enumerate(gen_specs(max_ops, arity)):
        if i >= budget_specs:
            break
        res = optimize(prog, consts, n, name=f"mine_{i}", max_cost=3,
                       smt_instrs=3, width=width, use_cache=False,
                       verbose=verbose, lean="inline")
        if res["status"] == "PROVED" and res["cost"] < res["spec_cost"]:
            proved.append({"name": f"mine_{i}", "spec": prog,
                           "consts": consts, "cand": res["prog"],
                           "cand_consts": res["consts"], "width": width,
                           "lean_sha": res.get("lean", "")})
    return proved


def _tree_of(prog, consts, n_inputs):
    from egraph import _spec_tree
    return _spec_tree(prog, consts, n_inputs, 64)


def _cpp_pattern(t, binds):
    if t[0] == "var":
        return binds.setdefault(t[1], f"V{t[1]}")
    if t[0] == "const":
        return f"m_SpecificInt({t[1]})"
    op = {"and": "m_And", "or": "m_Or", "xor": "m_Xor", "add": "m_Add",
          "sub": "m_Sub", "shl": "m_Shl", "lshr": "m_LShr", "mul": "m_Mul"}
    if t[0] not in op:
        raise ValueError(f"op non exportable InstCombine : {t[0]}")
    args = ", ".join(_cpp_pattern(k, binds) for k in t[1:])
    return f"{op[t[0]]}({args})"


def export_instcombine(rules, widths_proved):
    out = ["// Aegis-bv V21.3 — règles PROUVÉES Lean 4 (bv_decide).",
           "// TEMPLATE à revue humaine. Garde de largeur = périmètre prouvé.",
           "// MINIMALITÉ NON ÉTABLIE ; équivalence prouvée uniquement.", ""]
    for r in rules:
        if r.get("proof_status") != "LEAN_OK":
            continue
        ws = sorted(set(r.get("widths") or []))
        if not ws:
            continue
        try:
            lhs = _cpp_pattern(r["lhs_tree"], {})
            rhs = _cpp_pattern(r["rhs_tree"], {})
        except (ValueError, KeyError):
            continue
        guard = " || ".join(f"DL.getTypeSizeInBits(Ty) == {w}" for w in ws)
        out += [f"// {r.get('name')} — proof_scope={r.get('proof_scope')}",
                f"if ({guard}) {{",
                f"  if (match(I, {lhs})) {{",
                f"    // RHS prouvé : {rhs}",
                "    // TODO(revue) : construire Value* depuis le motif RHS.",
                "  }", "}"]
    return "\n".join(out) + "\n"


def export_isle(rules):
    out = [";; Aegis-bv V21.3 — règles PROUVÉES Lean 4. TEMPLATE à revue.",
           ";; Le périmètre de largeur prouvée est un garde explicite.", ""]
    for r in rules:
        if r.get("proof_status") != "LEAN_OK":
            continue
        ws = sorted(set(r.get("widths") or []))
        if not ws:
            continue
        out.append(f"(rule ({r.get('name')})")
        out.append(f"  ;; widths_proved = {ws}")
        out.append("  ;; TODO(revue) : motif ISLE lhs/rhs + garde de type.")
        out.append("  )")
    return "\n".join(out) + "\n"


def load_proved_rules():
    from egraph import load_rules, rules_path
    rules = load_rules()
    try:
        with open(rules_path(), encoding="utf-8") as f:
            raw = json.load(f)
    except (OSError, ValueError):
        return []
    by_key = {r.get("key"): r for r in raw.get("rules", [])}
    out = []
    for r in rules:
        meta = by_key.get(r.get("key"), {})
        if meta.get("proof_status") != "LEAN_OK":
            continue
        out.append(dict(meta, lhs_tree=r["lhs"], rhs_tree=r["rhs"]))
    return out
