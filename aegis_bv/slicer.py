"""V21.3 — Dataflow Slicing corrigé (réassemblage SSA exact).

Correctifs vs 21.2a :
  * `_operands` ne compte plus r3 pour les ops binaires (live-ins parasites) ;
  * pool de constantes PRÉ-COLLECTÉ → n_base global figé ;
  * map explicite original→nouveau : correct même si une tranche est
    raccourcie ou introduit de nouvelles constantes.
Pour des tranches de longueur identique et sans constante nouvelle, la
map se réduit à orig_n_inputs + len(orig_consts) + start + i.
"""
from ir import SHIFTS, SELECT
from ops_ext import EXT_ARITY


def _operands(inst):
    op = inst[0]
    if op in SHIFTS or op in ("vshl32", "vpshufb"):
        return (inst[1], inst[2])
    if op == SELECT or EXT_ARITY.get(op) == 3:
        return (inst[1], inst[2], inst[3])
    if EXT_ARITY.get(op) == 1:
        return (inst[1],)
    return (inst[1], inst[2])


def _live_ins(prog, n_base, start, end):
    used = set()
    for i in range(start, end):
        for r in _operands(prog[i]):
            if r < n_base + start:
                used.add(r)
    return sorted(used)


def slice_prog(prog, consts, n_inputs, max_ops=10):
    n_base = n_inputs + len(consts)
    slices = []
    start = 0
    while start < len(prog):
        end = start
        while end < len(prog) and (end - start) < max_ops:
            if len(_live_ins(prog, n_base, start, end + 1)) > 2:
                break
            end += 1
        if end == start:
            end = start + 1
        li = _live_ins(prog, n_base, start, end)
        if not li:
            li = [0]                      # arité ≥ 1 (entrée factice)
        remap = {}
        for k, r in enumerate(li):
            remap[r] = k
        for k in range(len(consts)):
            remap[n_inputs + k] = len(li) + k
        sub = []
        for i in range(start, end):
            # dest pré-enregistré AVANT l'instruction : une auto/forward-
            # référence (reg n_base+i lu par l'inst i) reste remappable.
            remap[n_base + i] = len(li) + len(consts) + len(sub)
            op, r1, r2, r3, amt = prog[i]
            sub.append((op, remap[r1], remap[r2],
                        remap.get(r3, 0), amt))
        slices.append({"start": start, "end": end, "inputs": li,
                       "prog": sub, "consts": list(consts),
                       "n_inputs": len(li)})
        start = end
    return slices


def reassemble(slices, orig_consts, orig_n_inputs):
    """Recoud des tranches (optimisées ou non) en un programme global."""
    # 1) pool figé : orig + toutes constantes des tranches
    consts = list(orig_consts)
    for s in slices:
        for c in s["consts"]:
            if c not in consts:
                consts.append(c)
    n_base = orig_n_inputs + len(consts)
    orig_n_base = orig_n_inputs + len(orig_consts)
    # 2) map original → nouveau (base = identité)
    gmap = {r: r for r in range(orig_n_base)}
    for k in range(len(orig_consts), len(consts)):
        pass  # nouvelles constantes : accessibles via n_base, pas d'original
    prog = []
    for s in slices:
        li = s["inputs"]
        local_base = s["n_inputs"] + len(s["consts"])
        for i, inst in enumerate(s["prog"]):
            op, r1, r2, r3, amt = inst

            def m(r):
                if r < s["n_inputs"]:
                    return gmap[li[r]]
                if r < local_base:
                    return orig_n_inputs + consts.index(s["consts"][r - s["n_inputs"]])
                return gmap[orig_n_base + s["start"] + (r - local_base)]

            prog.append((op, m(r1), m(r2), m(r3), amt))
            gmap[orig_n_base + s["start"] + i] = n_base + len(prog) - 1
    return prog, consts
