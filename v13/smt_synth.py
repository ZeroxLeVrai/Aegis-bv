"""V15 — Étage 2 : synthèse SMT Bitwuzla QF_BV multi-largeur + constantes
magiques LIBRES + brisure de symétrie PROUVÉE SONORE.

Nouveautés :
  • width ∈ {8,16,32,64,128} : tout l'encodage est paramétré (sortes BV w).
  • free_consts=K : K registres symboliques C_0..C_{K-1} non contraints à un
    pool — Bitwuzla synthétise SIMULTANÉMENT les instructions ET la valeur
    exacte des constantes (masques SWAR, multiplicateurs magiques…). Les
    valeurs du modèle sont décodées, ajoutées au pool du candidat, puis
    l'équivalence COMPLÈTE est re-prouvée (jamais les seuls points CEGIS).
    Les shifts restent à quantité constante FIXE (les C_j ne servent que
    d'opérandes data — sémantique SMT-LIB des shifts ≥ w ≠ masque IR).
  • Brisure de symétrie sonore (2 contraintes) :
    (a) opérandes commutatifs ordonnés r1 ≤ r2 — symétrie EXACTE (échange
        libre), ÷2 par instruction commutative ;
    (b) ordonnancement canonique r1_i ≤ r1_{i+1} sous GARDE « reg(i) mort en
        aval ». ATTENTION (rigueur) : la version naive « i+1 n'utilise pas
        reg(i) » est ANTI-COMPLÈTE en SSA positionnel — échanger i et i+1
        casse les références des instructions k > i+1 vers reg(i), et la
        sortie est le DERNIER registre. Contre-exemple : programme où reg(i)
        est lu par i+2 et r1_i > r1_{i+1} est l'unique témoin. La garde
        complète (personne après i ne lit reg(i)) ne vise que des modèles à
        code mort : tout témoin de longueur minimale est sans code mort,
        donc jamais élagué — complétude préservée, modèles junk éliminés.

Références : bitwuzla/bitwuzla, cvc5 (SyGuS), google/souper (CEGIS),
AliveToolkit/alive2 (sémantique bit-précise).
"""

import time

from ir import (MASK, SHIFTS, ICMPS, SELECT, OPS, SCALAR_OPS, SIMD_OPS,
                COMMUTATIVE_ALL, MASK128, SIMD_L32, SIMD_H32, SIMD_ONES32,
                mask_for, simd_lane_mask, base_tests, prog_on_tests,
                shift_amt, op_cost)

MAX_CEX_ITER = 24


class Bz:
    """Contexte Bitwuzla minimal (TermManager + options + helpers), width w."""

    def __init__(self, timeout_s=600, width=64):
        import bitwuzla
        self.mod = bitwuzla
        self.width = width
        self.mask = mask_for(width)
        self.tm = bitwuzla.TermManager()
        opts = bitwuzla.Options()
        try:
            opts.set(bitwuzla.Option.PRODUCE_MODELS, True)
        except Exception:
            pass
        ms = max(1000, int(timeout_s * 1000))
        self.timeout_active = False
        for opt_name in ("TIMEOUT", "TIME_LIMIT_PER"):
            try:
                opts.set(getattr(bitwuzla.Option, opt_name), ms)
                self.timeout_active = True
                break
            except AttributeError:
                continue
        if not self.timeout_active:
            import sys
            print("avertissement : bitwuzla sans option de timeout — "
                  "les budgets temps ne sont pas garanties", file=sys.stderr)
        self.bz = bitwuzla.Bitwuzla(self.tm, opts)
        self.sort = self.tm.mk_bv_sort(width)
        self.bsort = self.tm.mk_bv_sort(1)
        self.K = bitwuzla.Kind

    def val(self, v):
        return self.tm.mk_bv_value(self.sort, str(v & self.mask), 10)

    def zero(self):
        return self.val(0)

    def one(self):
        return self.val(1)

    def mk(self, kind, args):
        return self.tm.mk_term(kind, args)

    def const(self, name):
        return self.tm.mk_const(self.sort, name)

    def bool_const(self, name):
        return self.tm.mk_const(self.tm.mk_bool_sort(), name)

    def add(self, a, b): return self.mk(self.K.BV_ADD, [a, b])
    def sub(self, a, b): return self.mk(self.K.BV_SUB, [a, b])
    def mul(self, a, b): return self.mk(self.K.BV_MUL, [a, b])
    def xor(self, a, b): return self.mk(self.K.BV_XOR, [a, b])
    def and_(self, a, b): return self.mk(self.K.BV_AND, [a, b])
    def or_(self, a, b): return self.mk(self.K.BV_OR, [a, b])
    def shl(self, a, n): return self.mk(self.K.BV_SHL, [a, n])
    def ashr(self, a, n): return self.mk(self.K.BV_ASHR, [a, n])
    def shr(self, a, n): return self.mk(self.K.BV_SHR, [a, n])

    def rotl(self, a, n):
        return self.or_(self.shl(a, n),
                        self.shr(a, self.sub(self.val(self.width), n)))

    def rotr(self, a, n):
        return self.or_(self.shr(a, n),
                        self.shl(a, self.sub(self.val(self.width), n)))

    def eq(self, a, b): return self.mk(self.K.EQUAL, [a, b])
    def ult(self, a, b): return self.mk(self.K.BV_ULT, [a, b])
    def slt(self, a, b): return self.mk(self.K.BV_SLT, [a, b])
    def ite(self, c, t, e): return self.mk(self.K.ITE, [c, t, e])
    def neg(self, a): return self.mk(self.K.BV_NEG, [a])
    def not_(self, a): return self.mk(self.K.NOT, [a])
    def and_b(self, a, b): return self.mk(self.K.AND, [a, b])
    def or_b(self, a, b): return self.mk(self.K.OR, [a, b])
    def xor_b(self, a, b): return self.mk(self.K.XOR, [a, b])
    def imply(self, a, b): return self.or_b(self.not_(a), b)

    def assert_(self, f):
        self.bz.assert_formula(f)

    def check(self):
        from bitwuzla import Result
        r = self.bz.check_sat()
        if r == Result.UNSAT:
            return "UNSAT"
        if r == Result.SAT:
            return "SAT"
        return "UNKNOWN"

    def value_of(self, t):
        v = self.bz.get_value(t)
        s = v.str() if hasattr(v, "str") else str(v)
        s = s.strip()
        neg = s.startswith("-")
        if neg:
            s = s[1:]
        try:
            if s.startswith("#b"):
                r = int(s[2:], 2)
            elif s.startswith("#x"):
                r = int(s[2:], 16)
            elif s.startswith("#o"):
                r = int(s[2:], 8)
            elif s.startswith("0x") or s.startswith("0X"):
                r = int(s[2:], 16)
            else:
                r = int(s, 10)
        except ValueError:
            r = 0
        return (-r if neg else r) & self.mask

    def bool_value(self, t):
        v = self.bz.get_value(t)
        s = (v.str() if hasattr(v, "str") else str(v)).strip()
        return s == "true"


def _bz_simd(ctx, op, a, b):
    """Encodage SIMD 128 sans extracteurs indexés : SWAR + shifts constants
    (miroir exact de ir_eval, vérifié contre référence par voie)."""
    if op == "vxor128":
        return ctx.xor(a, b)
    if op == "vadd32":
        low = ctx.and_(ctx.add(ctx.and_(a, ctx.val(SIMD_L32)),
                               ctx.and_(b, ctx.val(SIMD_L32))),
                       ctx.val(MASK128))
        return ctx.xor(ctx.xor(low, ctx.and_(a, ctx.val(SIMD_H32))),
                       ctx.and_(b, ctx.val(SIMD_H32)))
    if op == "vsub32":
        nb = ctx.xor(b, ctx.val(MASK128))
        return _bz_simd(ctx, "vadd32", _bz_simd(ctx, "vadd32", a, nb),
                        ctx.val(SIMD_ONES32))
    raise ValueError(f"op SIMD non binaire : {op}")


def _bz_vshl32_const(ctx, a, amt):
    k = amt & 31
    return ctx.and_(ctx.shl(a, ctx.val(k)), ctx.val(simd_lane_mask(k)))


def _bz_vpshufb_const(ctx, a, idx):
    terms = []
    for i in range(16):
        c = (idx >> (8 * i)) & 0xFF
        if c & 0x80:
            continue
        byte = ctx.and_(ctx.shr(a, ctx.val(8 * (c & 15))), ctx.val(0xFF))
        terms.append(ctx.shl(byte, ctx.val(8 * i)))
    if not terms:
        return ctx.zero()
    out = terms[0]
    for t in terms[1:]:
        out = ctx.or_(out, t)
    return out


def prog_to_bz(ctx, prog, consts, n_inputs, X, Y, width=64):
    """Évalue un programme IR dans Bitwuzla sur x, y SYMBOLIQUES."""
    n_base = n_inputs + len(consts)
    regs = [X] + ([Y] if n_inputs == 2 else [])
    for c in consts:
        regs.append(ctx.val(c))
    for inst in prog:
        op, r1, r2, r3 = inst[0], inst[1], inst[2], inst[3]
        a, b = regs[r1], regs[r2]
        if op in SHIFTS:
            amt = shift_amt(inst, consts, n_inputs, width)
            if op == "shl":
                e = ctx.shl(a, ctx.val(amt))
            elif op == "lshr":
                e = ctx.shr(a, ctx.val(amt))
            elif op == "ashr":
                e = ctx.ashr(a, ctx.val(amt))
            elif op == "rotl":
                e = ctx.rotl(a, ctx.val(amt)) if amt else a
            else:
                e = ctx.rotr(a, ctx.val(amt)) if amt else a
        elif op == "vshl32":
            e = _bz_vshl32_const(ctx, a, shift_amt(inst, consts, n_inputs, width))
        elif op == "vpshufb":
            if not (n_inputs <= r2 < n_base):
                raise ValueError("vpshufb exige un registre constant (masque)")
            e = _bz_vpshufb_const(ctx, a, consts[r2 - n_inputs] & MASK128)
        elif op in ("vadd32", "vsub32", "vxor128"):
            e = _bz_simd(ctx, op, a, b)
        elif op == SELECT:
            e = ctx.ite(ctx.not_(ctx.eq(a, ctx.zero())), b, regs[r3])
        elif op == "icmpeq":
            e = ctx.ite(ctx.eq(a, b), ctx.one(), ctx.zero())
        elif op == "icmpult":
            e = ctx.ite(ctx.ult(a, b), ctx.one(), ctx.zero())
        elif op == "icmpslt":
            e = ctx.ite(ctx.slt(a, b), ctx.one(), ctx.zero())
        else:
            e = {"add": ctx.add, "sub": ctx.sub, "mul": ctx.mul,
                 "xor": ctx.xor, "and": ctx.and_, "or": ctx.or_}[op](a, b)
        regs.append(e)
    return regs[-1]


def symbolic_equiv_ir(cand_prog, spec_prog, consts, n_inputs, timeout_s=300,
                      spec_consts=None, width=64):
    """Équivalence COMPLÈTE sur x symbolique : (True, None) si UNSAT."""
    spec_consts = consts if spec_consts is None else spec_consts
    ctx = Bz(timeout_s, width)
    X = ctx.const("x")
    Y = ctx.const("y")
    cand = prog_to_bz(ctx, cand_prog, consts, n_inputs, X, Y, width)
    targ = prog_to_bz(ctx, spec_prog, spec_consts, n_inputs, X, Y, width)
    ctx.assert_(ctx.not_(ctx.eq(cand, targ)))
    res = ctx.check()
    if res == "UNSAT":
        return (True, None)
    if res == "SAT":
        return (False, (ctx.value_of(X),
                        ctx.value_of(Y) if n_inputs == 2 else 0))
    return (False, None)


def _ite_chain(ctx, pairs, default):
    cur = default
    for sel, val in reversed(pairs):
        cur = ctx.ite(sel, val, cur)
    return cur


def _onehot(ctx, name, n):
    return [ctx.bool_const(f"{name}_{j}") for j in range(n)]


def _exactly_one(ctx, sels):
    acc = sels[0]
    for s in sels[1:]:
        acc = ctx.or_b(acc, s)
    for i in range(len(sels)):
        for j in range(i + 1, len(sels)):
            ctx.assert_(ctx.or_b(ctx.not_(sels[i]), ctx.not_(sels[j])))
    ctx.assert_(acc)


def _solve_length(ctx, m, n_base, n_inputs, consts, reg_vals, target_vals,
                  n_points, cost_cap=None, free_consts=0, width=64):
    """Encode et résout la synthèse de m instructions sur n_points points.
    Retourne (prog | None, free_vals, status). Layout des registres :
    [entrées][constantes fixes][C_0..C_{K-1} libres][temporaires]."""
    ops = OPS if width == 128 else SCALAR_OPS
    n_ops = len(ops)
    ops_by_name = {op: k for k, op in enumerate(ops)}
    K = free_consts
    free_terms = [ctx.const(f"C_{j}") for j in range(K)]

    op_sels, r1_sels, r2_sels, r3_sels = [], [], [], []
    for i in range(m):
        cur = n_base + K + i
        op_sels.append(_onehot(ctx, f"op{i}", n_ops))
        r1_sels.append(_onehot(ctx, f"a{i}", cur))
        r2_sels.append(_onehot(ctx, f"b{i}", cur))
        r3_sels.append(_onehot(ctx, f"c{i}", cur))
        _exactly_one(ctx, op_sels[i])
        _exactly_one(ctx, r1_sels[i])
        _exactly_one(ctx, r2_sels[i])

    # ── (a) Symétrie commutative EXACTE : r1 ≤ r2 pour les op commutatifs ──
    comm_ks = [ops_by_name[o] for o in COMMUTATIVE_ALL if o in ops_by_name]
    for i in range(m):
        cur = n_base + K + i
        for k in comm_ks:
            for j in range(cur):
                for l in range(j):
                    ctx.assert_(ctx.or_b(
                        ctx.not_(op_sels[i][k]),
                        ctx.or_b(ctx.not_(r1_sels[i][j]),
                                 ctx.not_(r2_sels[i][l]))))

    # ── (b) Ordre canonique GARDE (sonore) : r1_i ≤ r1_{i+1} seulement si
    # reg(i) n'est lu par PERSONNE après i (modèle à code mort). Preuve :
    # tout témoin de longueur minimale est sans code mort (sinon on retire
    # l'instruction morte et recâble — témoin plus court, déjà cherché au
    # tour m' < m) ; la garde est fausse sur tout programme sans code mort,
    # donc aucun témoin minimal n'est élagué. La version SANS garde est
    # anti-complète en SSA positionnel (cf. docstring du module). ──
    def reads(k, reg):
        acc = ctx.or_b(r1_sels[k][reg], r2_sels[k][reg])
        if reg < len(r3_sels[k]):
            acc = ctx.or_b(acc, r3_sels[k][reg])
        return acc

    for i in range(m - 1):
        t_i = n_base + K + i
        guard = ctx.not_(reads(i + 1, t_i))
        for k in range(i + 2, m):
            guard = ctx.and_b(guard, ctx.not_(reads(k, t_i)))
        cur = n_base + K + i
        for j in range(1, cur):
            for l in range(j):
                ctx.assert_(ctx.or_b(
                    ctx.not_(guard),
                    ctx.or_b(ctx.not_(r1_sels[i][j]),
                             ctx.not_(r1_sels[i + 1][l]))))

    if cost_cap is not None:
        cost_terms = []
        for i in range(m):
            for k, op in enumerate(ops):
                if op_cost(op):
                    cost_terms.append(ctx.ite(op_sels[i][k],
                                              ctx.val(op_cost(op)), ctx.zero()))
        if cost_terms:
            total = cost_terms[0]
            for t in cost_terms[1:]:
                total = ctx.add(total, t)
            ctx.assert_(ctx.ult(total, ctx.val(cost_cap)))

    shift_names = [ops_by_name[s] for s in SHIFTS]
    const_shift_names = [ops_by_name[s] for s in ("vshl32", "vpshufb")
                         if s in ops_by_name]
    icmp_names = [ops_by_name[s] for s in ICMPS]
    noshar = ("xor", "sub", "and", "or") + (("vxor128",) if width == 128 else ())
    noshar_names = [ops_by_name[s] for s in noshar]
    select_k = ops_by_name[SELECT]
    const_regs = list(range(n_inputs, n_base))

    for i in range(m):
        cur = n_base + K + i
        shift_any = None
        for k in shift_names + const_shift_names:
            shift_any = op_sels[i][k] if shift_any is None \
                else ctx.or_b(shift_any, op_sels[i][k])
        r2_is_const = None
        for j in const_regs:
            r2_is_const = r2_sels[i][j] if r2_is_const is None \
                else ctx.or_b(r2_is_const, r2_sels[i][j])
        if shift_any is not None and r2_is_const is not None:
            ctx.assert_(ctx.imply(shift_any, r2_is_const))
        icmp_any = None
        for k in icmp_names:
            icmp_any = op_sels[i][k] if icmp_any is None \
                else ctx.or_b(icmp_any, op_sels[i][k])
        if icmp_any is not None:
            for j in range(cur):
                ctx.assert_(ctx.imply(icmp_any, ctx.or_b(
                    ctx.not_(r1_sels[i][j]), ctx.not_(r2_sels[i][j]))))
        noshar_any = None
        for k in noshar_names:
            noshar_any = op_sels[i][k] if noshar_any is None \
                else ctx.or_b(noshar_any, op_sels[i][k])
        if noshar_any is not None:
            for j in range(cur):
                ctx.assert_(ctx.imply(noshar_any, ctx.or_b(
                    ctx.not_(r1_sels[i][j]), ctx.not_(r2_sels[i][j]))))
        r3_any = None
        for j in range(cur):
            r3_any = r3_sels[i][j] if r3_any is None \
                else ctx.or_b(r3_any, r3_sels[i][j])
        ctx.assert_(ctx.imply(op_sels[i][select_k], r3_any))
        for j in range(cur):
            ctx.assert_(ctx.imply(op_sels[i][select_k], ctx.or_b(
                ctx.not_(r2_sels[i][j]), ctx.not_(r3_sels[i][j]))))

    for t in range(n_points):
        rvals = list(reg_vals[t]) + free_terms
        for i in range(m):
            cur = n_base + K + i
            r1v = _ite_chain(ctx, [(r1_sels[i][j], rvals[j])
                                   for j in range(cur)], ctx.zero())
            r2v = _ite_chain(ctx, [(r2_sels[i][j], rvals[j])
                                   for j in range(cur)], ctx.zero())
            r3v = _ite_chain(ctx, [(r3_sels[i][j], rvals[j])
                                   for j in range(cur)], ctx.zero())
            amt = _ite_chain(ctx, [(r2_sels[i][j],
                                    ctx.val(consts[j - n_inputs] & (width - 1)))
                                   for j in const_regs], ctx.zero())
            terms = []
            for k, op in enumerate(ops):
                if op in SHIFTS:
                    f = {"shl": ctx.shl, "ashr": ctx.ashr, "lshr": ctx.shr,
                         "rotl": ctx.rotl, "rotr": ctx.rotr}[op]
                    terms.append((op_sels[i][k], f(r1v, amt)))
                elif op == "vshl32":
                    tv = _ite_chain(ctx, [
                        (r2_sels[i][j],
                         _bz_vshl32_const(ctx, r1v, consts[j - n_inputs] & 31))
                        for j in const_regs], ctx.zero())
                    terms.append((op_sels[i][k], tv))
                elif op == "vpshufb":
                    tv = _ite_chain(ctx, [
                        (r2_sels[i][j],
                         _bz_vpshufb_const(ctx, r1v,
                                           consts[j - n_inputs] & MASK128))
                        for j in const_regs], ctx.zero())
                    terms.append((op_sels[i][k], tv))
                elif op in ("vadd32", "vsub32", "vxor128"):
                    terms.append((op_sels[i][k], _bz_simd(ctx, op, r1v, r2v)))
                elif op in ICMPS:
                    if op == "icmpeq":
                        c = ctx.eq(r1v, r2v)
                    elif op == "icmpult":
                        c = ctx.ult(r1v, r2v)
                    else:
                        c = ctx.slt(r1v, r2v)
                    terms.append((op_sels[i][k],
                                  ctx.ite(c, ctx.one(), ctx.zero())))
                elif op == SELECT:
                    terms.append((op_sels[i][k], ctx.ite(
                        ctx.not_(ctx.eq(r1v, ctx.zero())), r2v, r3v)))
                else:
                    f = {"add": ctx.add, "sub": ctx.sub, "mul": ctx.mul,
                         "xor": ctx.xor, "and": ctx.and_, "or": ctx.or_}[op]
                    terms.append((op_sels[i][k], f(r1v, r2v)))
            tmp = _ite_chain(ctx, terms, ctx.zero())
            rvals.append(tmp)
        ctx.assert_(ctx.eq(rvals[-1], target_vals[t]))

    status = ctx.check()
    if status != "SAT":
        return (None, [], status)

    def sel_index(sels):
        for j, s in enumerate(sels):
            if ctx.bool_value(s):
                return j
        return 0

    free_vals = [ctx.value_of(c) for c in free_terms]
    cand_consts = list(consts) + free_vals
    prog = []
    for i in range(m):
        op = ops[sel_index(op_sels[i])]
        r1 = sel_index(r1_sels[i])
        r2 = sel_index(r2_sels[i])
        r3 = sel_index(r3_sels[i])
        amt = shift_amt((op, r1, r2, r3, 0), cand_consts, n_inputs, width) \
            if op in SHIFTS or op == "vshl32" else 0
        prog.append((op, r1, r2, r3, amt))
    return (prog, free_vals, "SAT")


def synthesize_with_consts(spec_prog, consts, n_inputs, max_instrs=6,
                           max_points=32, time_budget=600, cost_cap=None,
                           verbose=True, free_consts=0, width=64):
    """Synthèse CEGIS complète. Retourne (prog | None, cand_consts, cost,
    status). cand_consts = consts + valeurs des constantes libres décodées.
    La vérification finale est l'équivalence symbolique COMPLÈTE."""
    t_start = time.time()
    tests = list(base_tests(n_inputs, width))
    cex_seen = set()
    for m in range(1, max_instrs + 1):
        if cost_cap is not None and m >= cost_cap:
            break
        while True:
            remaining = time_budget - (time.time() - t_start)
            if remaining < 2:
                return (None, list(consts), 0, "TIMEOUT")
            target_vals = prog_on_tests(spec_prog, consts, n_inputs, tests, width)
            ctx = Bz(max(1.0, remaining), width)
            reg_vals = []
            for (x, y) in tests:
                row = [ctx.val(x)] + ([ctx.val(y)] if n_inputs == 2 else [])
                row += [ctx.val(c) for c in consts]
                reg_vals.append(row)
            tvals = [ctx.val(v) for v in target_vals]
            prog, free_vals, status = _solve_length(
                ctx, m, n_inputs + len(consts), n_inputs, consts,
                reg_vals, tvals, len(tests), cost_cap=cost_cap,
                free_consts=free_consts, width=width)
            if status == "UNKNOWN":
                if verbose:
                    print("      ⏱ SMT UNKNOWN (budget/indéterminé) — "
                          "recherche SMT incomplète, aucun candidat cru")
                return (None, list(consts), 0, "UNKNOWN")
            if status == "UNSAT":
                break
            cand_consts = list(consts) + free_vals
            ok, cex = symbolic_equiv_ir(
                prog, spec_prog, cand_consts, n_inputs,
                timeout_s=max(1.0, time_budget - (time.time() - t_start)),
                spec_consts=consts, width=width)
            cost = sum(op_cost(p[0]) for p in prog)
            if ok and cost_cap is not None and cost >= cost_cap:
                continue
            if ok:
                if verbose:
                    msg = (f"      ★ SMT : programme de {m} instr. (coût {cost}) "
                           f"prouvé équivalent en {time.time() - t_start:.1f}s")
                    if free_vals:
                        msg += "  constantes libres : " + ", ".join(
                            f"0x{v:x}" for v in free_vals)
                    print(msg)
                return (prog, cand_consts, cost, "FOUND")
            if cex is None or cex in cex_seen or len(tests) >= max_points:
                break
            cex_seen.add(cex)
            tests.append(cex)
            if verbose:
                print(f"      ↻ CEX SMT x=0x{cex[0]:016x}"
                      + (f" y=0x{cex[1]:016x}" if n_inputs == 2 else ""))
    return (None, list(consts), 0, "NO_CANDIDATE")


def smt_synthesize(spec_prog, consts, n_inputs, max_instrs=6,
                   max_points=32, time_budget=600, cost_cap=None, verbose=True):
    """API historique V13 (3-tuple) — inchangée, width=64, sans constantes
    libres. Les nouveaux appelants utilisent synthesize_with_consts."""
    prog, _consts, cost, status = synthesize_with_consts(
        spec_prog, consts, n_inputs, max_instrs=max_instrs,
        max_points=max_points, time_budget=time_budget, cost_cap=cost_cap,
        verbose=verbose, free_consts=0, width=64)
    return (prog, cost, status)
