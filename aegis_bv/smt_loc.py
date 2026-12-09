"""V21.2b chantier 9 — encodage par variables de localisation acycliques.

HONNÊTETÉ : avec un layout SSA à indices fixes, `L_i < L_j` est déjà implied
par la construction ; ces variables sont donc REDONDANTES en théorie. Le
gain éventuel vient de la brisure de symétrie des paires indépendantes
adjacentes, formulée compactement. Aucun gain n'est revendiqué : mesurer.

Ce module ne produit QUE des candidats ; la chaîne d'oracles reste intacte.
"""
from ir import SYNTH_OPS, SCALAR_OPS, COMMUTATIVE_ALL, SHIFTS, ICMPS, SELECT


def add_location_constraints(ctx, m, n_base, K, op_sels, r1_sels, r2_sels,
                             r3_sels, ops):
    """L_i ∈ [0, m), tous distincts, acycliques, sortie = position maximale.

    Retourne la liste des termes L (pour instrumentation/tests).
    """
    if m <= 1:
        return []
    # V22.2 : m.bit_length() (et non (m-1).bit_length()) — avec m == 2,
    # l'ancien encodage produisait des valeurs L sur 1 bit et Bitwuzla
    # rejetait `value '2' does not fit into a bit-vector of size '1'`.
    bits = max(1, m.bit_length())
    L = [ctx.tm.mk_const(ctx.tm.mk_bv_sort(bits), f"L_{i}") for i in range(m)]

    def lt(a, b):
        return ctx.mk(ctx.K.BV_ULT, [a, b])

    def val(v):
        return ctx.tm.mk_bv_value(ctx.tm.mk_bv_sort(bits), str(v), 10)

    # bornes + injectivité (acyclicité stricte sur l'ordre topologique)
    for i in range(m):
        ctx.assert_(lt(L[i], val(m)))
        for j in range(i + 1, m):
            ctx.assert_(ctx.not_(ctx.eq(L[i], L[j])))

    # toute lecture d'un temporaire impose L_prod < L_cons
    for i in range(m):
        cur = n_base + K + i
        for sels in (r1_sels[i], r2_sels[i], r3_sels[i]):
            for j in range(n_base + K, cur):
                k = j - (n_base + K)
                ctx.assert_(ctx.imply(sels[j], lt(L[k], L[i])))

    # la dernière instruction produit la sortie : position maximale
    for i in range(m - 1):
        ctx.assert_(lt(L[i], L[m - 1]))

    # brisure compacte : paires adjacentes INDÉPENDANTES (aucune lecture
    # mutuelle) → ordre canonique sur la clé (op, r1, r2). Sonore : deux
    # instructions indépendantes commutent, le témoin existe réordonné.
    ops_by_name = {o: k for k, o in enumerate(ops)}
    comm = [ops_by_name[o] for o in COMMUTATIVE_ALL if o in ops_by_name]
    for i in range(m - 1):
        cur = n_base + K + i
        t_i = cur
        t_j = cur + 1
        reads_next = ctx.or_b(r1_sels[i + 1][t_i], r2_sels[i + 1][t_i])
        if t_i < len(r3_sels[i + 1]):
            reads_next = ctx.or_b(reads_next, r3_sels[i + 1][t_i])
        indep = ctx.not_(reads_next)
        for k in comm:
            for j in range(cur):
                for l in range(j):
                    ctx.assert_(ctx.or_b(
                        ctx.not_(indep),
                        ctx.or_b(ctx.not_(op_sels[i][k]),
                                 ctx.or_b(ctx.not_(r1_sels[i][j]),
                                          ctx.not_(r2_sels[i][l])))))
    return L
