# Aegis-bv 0.4.6 — templates BRANCHLESS prouvés (lifting phi → select puis
# réécriture arithmétique du suffixe select(icmp)).
#
# TERRITOIRE : x86-64 sans cmov → les compilateurs émettent une branche ;
# la forme masque arithmétique (y ^ ((x ^ y) & (0 - icmp))) est équivalente
# ENTIÈREMENT (sémantique enveloppée 64 bits, aucune hypothèse nsw/nuw) et
# prouvable par bv_decide. Les formes smin/smax ARITHMÉTIQUES classiques
# (min(x,y) = y ^ ((x^y) & (x - y) >> 63)) sont FAUSSES en sémantique
# enveloppée pour les extrêmes signés — volontairement ABSENTES.
#
# FAIL-CLOSED : ces formes sont des GÉNÉRATEURS de candidats — le juge
# (Lean 4 bv_decide + audit d'axiomes) reste seul arbitre ; sans Lean,
# certify_* retourne NO_LEAN, jamais un OK.


def _tpl(name, spec, cand, spec_consts, cand_consts, n_inputs, width):
    return {"name": name, "spec": spec, "cand": cand,
            "spec_consts": spec_consts, "cand_consts": cand_consts,
            "n_inputs": n_inputs, "width": width}


def templates(width=64):
    """[(template dict)] — x = reg0, y = reg1 (abs : x seul)."""
    w = width
    ones = (1 << w) - 1
    out = []

    # abs(x) : select(x <s 0, 0 - x, x) → (x ^ (x >>>a (w-1))) - (x >>>a (w-1))
    # spec : consts [0] → reg1 = 0 ; reg2 = icmpslt(x, 0) ;
    #        reg3 = sub(0, x) ; reg4 = select(2, 3, 0)
    abs_spec = [("icmpslt", 0, 1, 0, 0), ("sub", 1, 0, 0, 0),
                ("select", 2, 3, 0, 0)]
    # cand : consts [0, w-1] → n_inputs=1 : reg0 = x ; reg1 = 0, reg2 = w-1 ;
    #        base 3 : reg3 = ashr(x, w-1) ; reg4 = xor(x, reg3) ;
    #        reg5 = sub(reg4, reg3)
    abs_cand = [("ashr", 0, 2, 0, 0), ("xor", 0, 3, 0, 0),
                ("sub", 4, 3, 0, 0)]
    out.append(_tpl("abs64", abs_spec, abs_cand, [0], [0, w - 1], 1, w))

    # umin(x, y) : select(x <u y, x, y) → y ^ ((x ^ y) & (0 - (x <u y)))
    # spec : reg2 = icmpult(x, y) ; reg3 = select(2, 0, 1)
    umin_spec = [("icmpult", 0, 1, 0, 0), ("select", 2, 0, 1, 0)]
    # cand : consts [0] → reg2 = 0 ; base 3 :
    #   reg3 = icmpult(x, y) ; reg4 = sub(0, reg3) = masque ;
    #   reg5 = xor(x, y) ; reg6 = and(reg5, reg4) ; reg7 = xor(y, reg6)
    umin_cand = [("icmpult", 0, 1, 0, 0), ("sub", 2, 3, 0, 0),
                 ("xor", 0, 1, 0, 0), ("and", 5, 4, 0, 0),
                 ("xor", 1, 6, 0, 0)]
    out.append(_tpl("umin64", umin_spec, umin_cand, [], [0], 2, w))

    # umax(x, y) : select(y <u x, x, y) → x ^ ((x ^ y) & (0 - (x <u y)))
    umax_spec = [("icmpult", 1, 0, 0, 0), ("select", 2, 0, 1, 0)]
    umax_cand = [("icmpult", 0, 1, 0, 0), ("sub", 2, 3, 0, 0),
                 ("xor", 0, 1, 0, 0), ("and", 5, 4, 0, 0),
                 ("xor", 0, 6, 0, 0)]
    out.append(_tpl("umax64", umax_spec, umax_cand, [], [0], 2, w))

    # cmask(x, y) : select(x <u y, -1, 0) → 0 - (x <u y)
    # spec : consts [0, -1] → reg2 = 0, reg3 = -1 :
    #   reg4 = icmpult(x, y) ; reg5 = select(4, 3, 2)
    cmask_spec = [("icmpult", 0, 1, 0, 0), ("select", 4, 3, 2, 0)]
    # cand : consts [0] → reg2 = 0 ; base 3 :
    #   reg3 = icmpult(x, y) ; reg4 = sub(0, reg3)
    cmask_cand = [("icmpult", 0, 1, 0, 0), ("sub", 2, 3, 0, 0)]
    out.append(_tpl("cmask64", cmask_spec, cmask_cand, [0, ones], [0], 2, w))
    return out


def get_template(name, width=64):
    for t in templates(width):
        if t["name"] == name:
            return t
    return None


def rewrite_suffix(prog, consts, n_inputs, width=64):
    """Réécrit le suffixe select(icmp) FINAL d'un prog en forme branchless.

    Détecte : dernière instruction = select dont la condition (r1) est le
    résultat d'un icmp du prog. Forme arithmétique du masque (pas besoin de
    all-ones : le XOR final fait l'inversion) :
      icmp = icmp(x, y)         (1 si vrai, 0 sinon)
      m    = 0 - icmp           (tout-1 si vrai, 0 sinon)
      d    = T ^ F
      res  = F ^ (d & m)        (= T si icmp ≠ 0, F sinon — même convention
                                 que select : cond ≠ 0 → then)
    Retourne (prog2, consts2) — candidat GÉNÉRATEUR : le pipeline ne le
    retient que si Lean le prouve et que le coût/latence le justifie.
    None si le motif est absent (fail-soft)."""
    if len(prog) < 2:
        return None
    sel = prog[-1]
    if sel[0] != "select":
        return None
    icmp = None
    for inst in reversed(prog[:-1]):
        if inst[0] in ("icmpult", "icmpslt", "icmpeq"):
            icmp = inst
            break
    if icmp is None:
        return None
    i_at = prog.index(icmp)
    head = list(prog[:i_at])
    middle = list(prog[i_at + 1:-1])
    t_reg, f_reg = sel[2], sel[3]
    base = n_inputs + len(consts)
    new_consts = list(consts)
    zero_reg = base
    new_consts.append(0)
    icmp_reg = base + 1
    m_reg = base + 2
    d_reg = base + 3
    dm_reg = base + 4
    prog2 = head + middle + [
        (icmp[0], icmp[1], icmp[2], 0, 0),
        ("sub", zero_reg, icmp_reg, 0, 0),
        ("xor", t_reg, f_reg, 0, 0),
        ("and", d_reg, m_reg, 0, 0),
        ("xor", f_reg, dm_reg, 0, 0),
    ]
    return prog2, new_consts


def certify_template(name, width=64, timeout=120):
    """Prouve UN template par bv_decide : (status, info, dt, mode).

    targ = forme select(icmp) (le motif que le front-end LLVM produit après
    le lifting phi→select) ; cand = forme arithmétique branchless. Le juge
    est lean_judge.certify_ex — fail-closed (NO_LEAN sans Lean, jamais un
    OK sans preuve réelle)."""
    from ir import prog_to_lean, spec_to_lean
    from lean_judge import certify_ex
    t = get_template(name, width)
    if t is None:
        raise ValueError(f"template branchless inconnu : {name!r}")
    targ = spec_to_lean(t["spec"], t["spec_consts"], t["n_inputs"],
                        None, width)
    cand = prog_to_lean(t["cand"], t["cand_consts"], t["n_inputs"],
                        None, width)
    return certify_ex(f"aegis_bl_{name}", targ, cand, t["n_inputs"],
                      width=width, proof_mode="bv", timeout=timeout)


def certify_all(width=64, timeout=120):
    """{name: (status, info, dt, mode)} — tous les templates, fail-closed."""
    return {t["name"]: certify_template(t["name"], width, timeout)
            for t in templates(width)}
