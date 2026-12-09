"""V21.2a — Analyse Known-Bits sonore sur l'e-graph (chantier 7).

Module ADDITIF : il n'édite pas egraph.py, il opère sur une instance EGraph
existante via g.union / g.add. Soundness :
  * les known-bits par e-classe sont calculés avec ir.kb_op / ir.kb_shift
    (sur-approximations sonores) ;
  * lors d'une fusion, on INTERSECTE (kz1&kz2, ko1&ko2) — jamais d'union de
    connaissances non prouvées ;
  * une classe n'est pliée en constante QUE si (kz|ko)==mask (entièrement
    connue). Le candidat résultant reste re-vérifié par les oracles.
Opt-in : AEGIS_KB=1 (hook dans egraph.saturate). Aucun effet par défaut.
"""
from ir import SHIFTS, kb_const, kb_op, kb_shift


def _enode_kb(g, enode, kz, ko):
    op = enode[0]
    if op == "var":
        return (0, 0)
    if op == "const":
        return kb_const(enode[1], g.width)
    kids = [g.find(k) for k in enode[1:]]
    if op in SHIFTS or op == "vshl32":
        cval = None
        for e in g.classes.get(kids[1], []):
            if e[0] == "const":
                cval = e[1]
                break
        if cval is None:
            return (0, 0)
        amt = cval & (31 if op == "vshl32" else g.width - 1)
        z1, o1 = kz[kids[0]], ko[kids[0]]
        return kb_shift(op if op != "vshl32" else "shl", z1, o1, amt, g.width)
    r1, r2 = kids[0], kids[1]
    r3 = kids[2] if len(kids) > 2 else 0
    return kb_op(op, kz, ko, r1, r2, r3, g.width)


def compute_kb(g):
    """(kz, ko) par e-classe, indexés par id de classe. Point fixe borné."""
    n = g.n
    kz = [0] * n
    ko = [0] * n
    for cid in range(n):
        for e in g.classes.get(cid, []):
            if e[0] == "const":
                z, o = kb_const(e[1], g.width)
                kz[cid] |= z
                ko[cid] |= o
    for _ in range(4):
        changed = False
        for cid in range(n):
            z_acc, o_acc = None, None
            for e in g.classes.get(cid, []):
                z, o = _enode_kb(g, e, kz, ko)
                if z_acc is None:
                    z_acc, o_acc = z, o
                else:
                    z_acc &= z
                    o_acc &= o
            if z_acc is None:
                continue
            if (z_acc & ~kz[cid]) or (o_acc & ~ko[cid]):
                kz[cid] |= z_acc
                ko[cid] |= o_acc
                changed = True
        if not changed:
            break
    return kz, ko


def fold_known(g):
    """Plie les classes entièrement connues en constantes. Retourne #fusions."""
    kz, ko = compute_kb(g)
    merged = 0
    for cid in sorted({g.find(c) for c in g.classes}):
        if (kz[cid] | ko[cid]) == g.mask:
            target = g.add(("const", ko[cid]))
            if g.find(cid) != g.find(target):
                g.union(cid, target)
                merged += 1
    return merged
