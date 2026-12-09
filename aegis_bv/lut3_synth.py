"""V21.3 — découverte algorithmique de lut3 et de motifs SWAR→SIMD.

lut3 : on évalue la spec avec A/B/C = motifs 0xF0/0xCC/0xAA répliqués.
Chaque position de bit j couvre la combinaison (j&7) ; l'octet résultat
EST l'imm8. Aucune table pré-calculée, aucun nom de cible (règle 1).

SWAR→SIMD : on teste l'égalité extensionnelle de la spec avec vadd32 /
vsub32 / vxor128 sur les voies, puis on PROPOSE le candidat. Les oracles
du pipeline re-vérifient tout (règle 2).
"""
from ir import ir_eval, prog_cost, SELECT, SHIFTS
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


def _eval_at(prog, consts, n_inputs, vals, width):
    regs = list(vals[:n_inputs]) + [c & ((1 << width) - 1) for c in consts]
    for inst in prog:
        op, r1, r2, r3 = inst[0], inst[1], inst[2], inst[3]
        if op in SHIFTS or op == "vshl32":
            amt = consts[r2 - n_inputs] & (31 if op == "vshl32" else width - 1)
            regs.append(ir_eval(op, regs[r1], amt, 0, width))
        else:
            regs.append(ir_eval(op, regs[r1], regs[r2], regs[r3], width,
                                imm=inst[4]))
    return regs[-1]


_BITWISE = ("and", "or", "xor")


def propose_lut3(spec_prog, consts, n_inputs, width=128):
    """Compresse un arbre bit-à-bit à ≤3 feuilles de BASE en une lut3.

    V22.2 : les registres TEMPORAIRES (r ≥ n_base) ne comptent plus comme
    feuilles — un arbre multi-instructions (x&y)^c, etc. est compressé en
    une seule lut3 de coût 1 au lieu d'être rejeté.
    """
    if width != 128 or not spec_prog:
        return None
    if any(p[0] not in _BITWISE for p in spec_prog):
        return None
    n_base = n_inputs + len(consts)
    leaves = sorted({r for p in spec_prog for r in _operands(p) if r < n_base})
    if len(leaves) != 3:
        return None
    m = (1 << width) - 1
    pat = [0, 0, 0]
    for k in range(8):
        for i in range(3):
            if (k >> (2 - i)) & 1:
                pat[i] |= 1 << k
    rep = lambda b: int.from_bytes(bytes([b]) * (width // 8), "little") & m
    vals = [0] * n_inputs
    for i, r in enumerate(leaves):
        v = rep(pat[i])
        if r < n_inputs:
            vals[r] = v
        else:
            if consts[r - n_inputs] & m != v:
                return None      # la feuille constante n'est pas le motif
    # On substitue les motifs : évaluation symbolique par minterms.
    sub = list(spec_prog)
    imm = 0
    probe = [rep(pat[0]), rep(pat[1]), rep(pat[2])]
    regs = {}
    for i, r in enumerate(leaves):
        regs[r] = probe[i]
    for inst in sub:
        op, r1, r2, r3 = inst[0], inst[1], inst[2], inst[3]
        a = regs[r1]; b = regs[r2]
        out = ir_eval(op, a, b, 0, width)
        regs[n_base + sub.index(inst)] = out
    out = regs[n_base + len(sub) - 1]
    for k in range(8):
        if (out >> k) & 1:
            imm |= 1 << k
    # pool de constantes : inchangé (les 3 feuilles sont des regs de base)
    prog = [("lut3", leaves[0], leaves[1], leaves[2], imm)]
    return prog, list(consts), prog_cost(prog)


def propose_swar(spec_prog, consts, n_inputs, width=128):
    """Détecte un SWAR scalaire 4×32 et propose vadd32/vsub32/vxor128.

    Test extensionnel sur des motifs de voie (déterministe), puis le
    pipeline re-prouve. Aucune règle par nom.
    """
    if width != 128 or n_inputs != 2 or not spec_prog:
        return None
    from ir import MASK128, SIMD_L32, SIMD_H32, SIMD_ONES32
    cands = [("vadd32", 0, 1, 0, 0), ("vsub32", 0, 1, 0, 0),
             ("vxor128", 0, 1, 0, 0)]
    pts = [(0, 0), (1, 1), (MASK128, 1), (1, MASK128),
           (SIMD_L32, SIMD_H32), (SIMD_H32, SIMD_L32),
           (0xFFFFFFFF, 0x00000001), (0x80000000, 0x80000000),
           (SIMD_ONES32, SIMD_ONES32)]
    for cand in cands:
        ok = True
        for (x, y) in pts:
            want = _eval_at(spec_prog, consts, n_inputs, [x, y], width)
            got = ir_eval(cand[0], x, y, 0, width)
            if want != got:
                ok = False
                break
        if ok:
            return [cand], [0, 1], 1
    return None
