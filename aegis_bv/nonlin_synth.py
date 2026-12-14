"""0.4.8 — Synthèse arithmétique non-linéaire (identités modulaires
composées, hors de portée du bit-blasting SMT sur les multiplications
64 bits).

Trois familles de motifs, chacun UNCONDITIONNELLEMENT VRAI en sémantique
enveloppée mod 2^w — jamais une heuristique :

A. RECONSTRUCTION DIV/MOD — x = d·(x / d) + (x % d) identité exacte de la
   division euclidienne (valable sur les entiers, donc sur les deux membres
   < 2^w mod 2^w). Motif : add(mul(udiv(x,d), d), urem(x,d)) (et ses
   commutations) → add(x, 0), coût 1 au lieu de 20+20+5+1.
   NB : la division « exacte » par inverse modulaire d⁻¹ (x·d·d⁻¹ = x) est
   FAUSSE en arithmétique enveloppée (contre-exemple w=3, d=3, x=3 :
   (3·3 mod 8) = 1, 1/3 = 0 ≠ 3) — JAMAIS émise, même dans un contexte
   mul(udiv) : seul le motif A (udiv ET urem présents) est structurellement
   correct. modinv() reste fourni (Newton) pour les usages prouvés.
B. RÉASSOCIATION MUL — mul(mul(x,a),b) → mul(x, a·b mod 2^w), coût 5 au
   lieu de 10 (l'associativité de la multiplication modulo 2^w est exacte).
C. CHAÎNES ADD/SUB CONSTANTES — add/sub enchaînés à constantes → un seul
   add(x, c) (coût 1 au lieu de 2), c replié modulo 2^w.

Ce module n'est qu'un GÉNÉRATEUR : tout candidat est intégralement
re-vérifié par les oracles du pipeline (diff_check + Lean 4 — les cibles
udiv/urem basculent automatiquement le juge en toNat + omega) comme ceux
des autres étages. Jamais un juge.
"""

from ir import MASK, prog_cost

_COST_ADD = 1
_COST_MUL = 5


def modinv(d, width):
    """Inverse modulaire de d impair modulo 2^width (Newton iteré), ou
    None si d est pair / hors largeur. d·modinv(d) ≡ 1 (mod 2^width)."""
    if width not in (8, 16, 32, 64, 128) or d <= 0 or d >= (1 << width):
        return None
    d &= (1 << width) - 1
    if d == 0 or d % 2 == 0:
        return None
    inv = 1
    for _ in range(width.bit_length() + 1):
        inv = (inv * (2 - d * inv)) & ((1 << width) - 1)
    return inv


def _const_val(r, consts, n_inputs):
    """Valeur de la constante référencée par r, ou None."""
    if not isinstance(r, int) or not n_inputs <= r < n_inputs + len(consts):
        return None
    return consts[r - n_inputs]


def _zero_reg(consts, n_inputs):
    """Registre de la constante 0 (ajoutée au pool si absente)."""
    if 0 in consts:
        return n_inputs + consts.index(0)
    return n_inputs + len(consts)


def _pat_divmod_reconstruction(spec_prog, consts, n_inputs, width):
    """Motif A : add(mul(udiv(x,d), d), urem(x,d)) → add(x, 0)."""
    n_base = n_inputs + len(consts)
    final = spec_prog[-1]
    if final[0] != "add":
        return None
    m_inst = r_inst = None
    for r in (final[1], final[2]):
        if not isinstance(r, int) or not n_base <= r < n_base + len(spec_prog) - 1:
            return None
        inst = spec_prog[r - n_base]
        if inst[0] == "mul" and m_inst is None:
            m_inst = inst
        elif inst[0] == "urem" and r_inst is None:
            r_inst = inst
        else:
            return None
    if m_inst is None or r_inst is None:
        return None
    u_inst = None
    d_ref_m = None
    for r in (m_inst[1], m_inst[2]):
        if isinstance(r, int) and n_base <= r < n_base + len(spec_prog) - 1 \
                and spec_prog[r - n_base][0] == "udiv" and u_inst is None:
            u_inst = spec_prog[r - n_base]
        elif isinstance(r, int) and r < n_base:
            d_ref_m = r
    if u_inst is None or d_ref_m is None:
        return None
    x_reg = u_inst[1]
    if not isinstance(x_reg, int) or not 0 <= x_reg < n_inputs:
        return None
    if r_inst[1] != x_reg:
        return None
    d_m = _const_val(d_ref_m, consts, n_inputs)
    d_u = _const_val(u_inst[2], consts, n_inputs)
    d_r = _const_val(r_inst[2], consts, n_inputs)
    if d_m is None or d_m == 0 or d_m != d_u or d_m != d_r:
        return None
    zero = _zero_reg(consts, n_inputs)
    new_consts = list(consts)
    if 0 not in consts:
        new_consts.append(0)
    prog = [("add", x_reg, zero, 0, 0)]
    return prog, new_consts, _COST_ADD


def _pat_mul_reassociation(spec_prog, consts, n_inputs, width):
    """Motif B : mul(mul(x,a),b) → mul(x, a·b mod 2^w)."""
    n_base = n_inputs + len(consts)
    final = spec_prog[-1]
    if final[0] != "mul":
        return None
    c_f = _const_val(final[1], consts, n_inputs)
    mid = final[2]
    if c_f is None:
        c_f = _const_val(final[2], consts, n_inputs)
        mid = final[1]
    if c_f is None or not isinstance(mid, int) \
            or not n_base <= mid < n_base + len(spec_prog) - 1:
        return None
    mid_inst = spec_prog[mid - n_base]
    if mid_inst[0] != "mul":
        return None
    c_i = _const_val(mid_inst[1], consts, n_inputs)
    x_reg = mid_inst[2]
    if c_i is None:
        c_i = _const_val(mid_inst[2], consts, n_inputs)
        x_reg = mid_inst[1]
    if c_i is None or not isinstance(x_reg, int) or not 0 <= x_reg < n_inputs:
        return None
    c = (c_i * c_f) & ((1 << width) - 1)
    new_consts = list(consts)
    if c in consts:
        creg = n_inputs + consts.index(c)
    else:
        creg = n_inputs + len(new_consts)
        new_consts.append(c)
    prog = [("mul", x_reg, creg, 0, 0)]
    return prog, new_consts, _COST_MUL


def _pat_const_chain(spec_prog, consts, n_inputs, width):
    """Motif C : add/sub enchaînés à constantes → add(x, c replié)."""
    n_base = n_inputs + len(consts)
    final = spec_prog[-1]
    if final[0] not in ("add", "sub"):
        return None
    c_f = _const_val(final[1], consts, n_inputs)
    inner = final[2]
    if c_f is None:
        c_f = _const_val(final[2], consts, n_inputs)
        inner = final[1]
    if c_f is None or not isinstance(inner, int) \
            or not n_base <= inner < n_base + len(spec_prog) - 1:
        return None
    inner_inst = spec_prog[inner - n_base]
    if inner_inst[0] not in ("add", "sub"):
        return None
    c_i = _const_val(inner_inst[1], consts, n_inputs)
    x_reg = inner_inst[2]
    if c_i is None:
        c_i = _const_val(inner_inst[2], consts, n_inputs)
        x_reg = inner_inst[1]
    if c_i is None or not isinstance(x_reg, int) or not 0 <= x_reg < n_inputs:
        return None
    m = (1 << width) - 1
    if final[0] == "add" and inner_inst[0] == "add":
        c = c_i + c_f
    elif final[0] == "add":
        c = c_f - c_i
    elif inner_inst[0] == "add":
        c = c_i - c_f
    else:
        c = -(c_i + c_f)
    c &= m
    new_consts = list(consts)
    if c in consts:
        creg = n_inputs + consts.index(c)
    else:
        creg = n_inputs + len(new_consts)
        new_consts.append(c)
    prog = [("add", x_reg, creg, 0, 0)]
    return prog, new_consts, _COST_ADD


_PATTERNS = (_pat_divmod_reconstruction, _pat_mul_reassociation,
             _pat_const_chain)


def synthesize(spec_prog, consts, n_inputs, width=64):
    """Applique le premier motif reconnu avec un gain de coût STRICT.

    Retourne (prog, consts, cost) ou None. Le candidat ne référence que
    des registres d'ENTRÉE et des constantes (jamais un temporaire de la
    spec : la réécriture remplace tout le programme). Exceptions → None
    (fail-soft, l'appelant re-try/except déjà)."""
    if not spec_prog or len(spec_prog) < 2 or width not in (8, 16, 32, 64,
                                                            128):
        return None
    spec_cost = prog_cost(spec_prog)
    for pat in _PATTERNS:
        try:
            res = pat(spec_prog, consts, n_inputs, width)
        except Exception:
            res = None
        if res is None:
            continue
        prog, new_consts, cost = res
        if cost >= spec_cost:
            continue
        return prog, new_consts, cost
    return None
