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


def slice_prog(prog, consts, n_inputs, max_ops=10, max_inputs=2):
    n_base = n_inputs + len(consts)
    slices = []
    start = 0
    while start < len(prog):
        end = start
        while end < len(prog) and (end - start) < max_ops:
            if len(_live_ins(prog, n_base, start, end + 1)) > max_inputs:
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
    # Les nouvelles constantes sont accessibles via n_base, sans registre original.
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


# ── V23 : Réécriture IR in-place (fail-closed) ──────────────────────────
# Quand un bloc pur d'un fichier .ll est prouvé équivalent par Lean 4
# (bv_decide), --rewrite-ir remplace les instructions d'origine par les
# instructions SSA optimisées. RÈGLE ABSOLUE : tout bloc dont le
# remplacement ne peut pas être rendu avec une certitude totale reste
# INCHANGÉ (fail-closed) — un seul doute ⇒ pas de réécriture.

import re as _re

from frontend import scan_ll_blocks

_LL_PRED = {"icmpeq": "eq", "icmpult": "ult", "icmpslt": "slt"}
_LL_BINOPS = ("add", "sub", "mul", "xor", "and", "or")


class _SkipBlock(Exception):
    """Le bloc ne peut pas être réécrit avec certitude → inchangé."""


def rewrite_ll_blocks(text, optimized_map, blocks=None):
    """Réassemble in-place les blocs `.ll` prouvés OK par Lean 4.

    optimized_map : {(func, index): {"prog", "consts", "n_inputs"}} — le
    prog candidat CERTIFIÉ équivalent au bloc. Retourne (new_text, keys)
    où keys = liste des blocs réellement réécrits. Tout bloc absent de la
    map, non prouvé, ou dont le rendu LLVM n'est pas prouvable à l'identique
    reste STRICTEMENT inchangé (fail-closed).

    blocks : liste de blocs précalculés (même format que scan_ll_blocks) ;
    défaut = re-scan regex du texte. Permet à opt_aegis de fusionner les
    blocs du parseur AST (ll_ast) avec ceux du scanner — la liste fournie
    est utilisée telle quelle, sans re-scan.

    Garde-fous par bloc (un seul échec ⇒ bloc inchangé) :
      * n_inputs identiques ;
      * aucune définition interne du segment (hors cible) utilisée en dehors
        du span (les temporaires morts pour la cible peuvent être vivants
        pour la suite de la fonction) ;
      * cible non redéfinie hors du span ;
      * ops tous rendables (add/sub/mul/xor/and/or, shifts à montant
        constant, icmp eq/ult/slt consommé uniquement par un select i1,
        select, udiv/urem à diviseur constant non nul, mulhu via
        expansion i128 zext+mul+lshr+trunc) — un icmp utilisé comme i64 ⇒
        refus (zext hors sous-ensemble) ;
      * constantes dans [0, 2^64) ;
      * noms SSA frais uniques dans TOUT le fichier ; la dernière
        instruction réutilise le nom de cible d'origine.
    """
    if blocks is None:
        blocks, _skipped = scan_ll_blocks(text)
    edits = []
    rewritten = []
    for block in blocks:
        key = (block["func"], block["index"])
        ent = optimized_map.get(key)
        if not ent:
            continue
        try:
            repl = _render_ll_block(text, block, ent)
        except _SkipBlock:
            continue
        if repl is None:
            continue
        start = block["spans"][0][0]
        end = block["spans"][-1][1]
        edits.append((start, end, repl))
        rewritten.append(key)
    new_text = text
    for start, end, repl in sorted(edits, key=lambda e: -e[0]):
        new_text = new_text[:start] + repl + new_text[end:]
    return new_text, rewritten


def _render_ll_block(text, block, ent):
    prog, cconsts, n_inputs = ent["prog"], ent["consts"], ent["n_inputs"]
    if not prog or n_inputs != block["n_inputs"]:
        return None
    spans = block["spans"]
    if not spans:
        return None
    target = block["value"]
    start, end = spans[0][0], spans[-1][1]
    # Les noms SSA LLVM sont scoped PAR FONCTION : un %t1 de @a ne peut
    # jamais confliger avec un %t1 de @b. Le check « defs utilisées hors
    # span » est donc restreint au corps de la fonction englobante — un
    # homonyme dans une AUTRE fonction ne doit pas bloquer la réécriture
    # (les segments CFG 0.4.8 déroulés redefine des noms courants).
    fs = text.rfind("define", 0, start)
    if fs < 0:
        fs = 0
    ob = text.find("{", fs)
    if ob < 0 or ob > start:
        ob = fs
    ce = text.find("\n}", start)
    if ce < 0:
        ce = len(text)
    outside = text[ob:ce][:start - ob] + text[ob:ce][end - ob:]
    # 1) un temp du segment (≠ cible) utilisé ailleurs ⇒ le supprimer
    #    casserait la suite : bloc inchangé.
    for name in block["defs"]:
        if name == target:
            continue
        if _re.search(r"%(" + _re.escape(name) + r")(?![\w.])", outside):
            return None
    # 2) la cible ne doit pas être redéfinie ailleurs (SSA défensif).
    if _re.search(r"%(" + _re.escape(target) + r")(?![\w.])\s*=", outside):
        return None
    if target not in block["defs"]:
        return None

    n_base = n_inputs + len(cconsts)
    n_prog = len(prog)

    def _uses(inst):
        op = inst[0]
        if op in SHIFTS:
            return (inst[1],)
        if op == SELECT or EXT_ARITY.get(op) == 3:
            return (inst[1], inst[2], inst[3])
        if EXT_ARITY.get(op) == 1:
            return (inst[1],)
        return (inst[1], inst[2])

    # 3) un résultat icmp ne peut alimenter qu'une condition de select i1.
    for i, inst in enumerate(prog):
        for pos, r in enumerate(_uses(inst)):
            if not n_base <= r < n_base + n_prog:
                continue
            j = r - n_base
            if prog[j][0] in _LL_PRED:
                if inst[0] == SELECT and pos == 0:
                    continue
                return None
    if prog[-1][0] in _LL_PRED:
        return None  # la cible du bloc est un i1 : pas rendable en i64

    # 4) noms frais uniques dans tout le fichier.
    used = set(_re.findall(r"%([\w.]+)", text))
    base = _re.sub(r"[^\w.]", "_", target)
    names = {}

    def fresh():
        k = 1
        while True:
            nm = f"{base}.o{k}"
            if nm not in used:
                used.add(nm)
                return nm
            k += 1

    def opnd(r):
        if 0 <= r < n_inputs:
            return "%" + block["inputs"][r]
        if n_inputs <= r < n_base:
            v = cconsts[r - n_inputs]
            if not isinstance(v, int) or not 0 <= v < (1 << 64):
                raise _SkipBlock()
            return str(v)
        if n_base <= r < n_base + n_prog:
            return "%" + names[r]
        raise _SkipBlock()

    lines = []
    for i, inst in enumerate(prog):
        op = inst[0]
        dst = target if i == n_prog - 1 else fresh()
        names[n_base + i] = dst
        if op in SHIFTS:
            r2 = inst[2]
            if not n_inputs <= r2 < n_base:
                raise _SkipBlock()  # shift dynamique non modélisé
            amt = cconsts[r2 - n_inputs] & 63
            lines.append(f"%{dst} = {op} i64 {opnd(inst[1])}, {amt}")
        elif op in _LL_PRED:
            lines.append(f"%{dst} = icmp {_LL_PRED[op]} i64 "
                         f"{opnd(inst[1])}, {opnd(inst[2])}")
        elif op == SELECT:
            lines.append(f"%{dst} = select i1 {opnd(inst[1])}, "
                         f"i64 {opnd(inst[2])}, i64 {opnd(inst[3])}")
        elif op in _LL_BINOPS:
            lines.append(f"%{dst} = {op} i64 {opnd(inst[1])}, {opnd(inst[2])}")
        elif op in ("udiv", "urem"):
            d = opnd(inst[2])
            if d == "0":
                # div/mod par zéro : UB en LLVM, valeur définie dans le modèle
                # IR (convention Std.BitVec) → aucun doute toléré (fail-closed).
                raise _SkipBlock()
            lines.append(f"%{dst} = {op} i64 {opnd(inst[1])}, {d}")
        elif op == "mulhu":
            # Produit haut 64×64 → 64 : expansion i128 explicite (zext +
            # mul + lshr 64 + trunc) — exactement la sémantique du mulhu
            # du modèle IR ; les noms intermédiaires sont frais (garde 4).
            za, zb, zm, zh = fresh(), fresh(), fresh(), fresh()
            lines.append(f"%{za} = zext i64 {opnd(inst[1])} to i128")
            lines.append(f"%{zb} = zext i64 {opnd(inst[2])} to i128")
            lines.append(f"%{zm} = mul i128 %{za}, %{zb}")
            lines.append(f"%{zh} = lshr i128 %{zm}, 64")
            lines.append(f"%{dst} = trunc i128 %{zh} to i64")
        else:
            raise _SkipBlock()

    first = text[start:end]
    indent = first[:len(first) - len(first.lstrip())]
    return indent + ("\n" + indent).join(lines)
