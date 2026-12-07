"""V13 — Étage 2 : vraie synthèse SMT Bitwuzla QF_BV (chantier 2).

Remplace le DFS Python de V12 : pour chaque longueur m, on crée des
variables symboliques de CHOIX (pas de valeurs) :
  • op_i  : sélecteur one-hot sur les 15 opérations (variables booléennes) ;
  • r1_i, r2_i, r3_i : sélecteurs one-hot sur les registres disponibles ;
et on contraint  eval(x_t) == target(x_t)  sur tous les points CEGIS dans
UN SEUL check_sat(). Le modèle décodé donne le programme IR.

Boucle CEGIS : SAT → décodage → vérification symbolique COMPLÈTE (x
symbolique) → UNSAT = preuve, SAT = contre-exemple réinjecté.
UNSAT sur les points ⇒ aucun programme de longueur m ne les satisfait ⇒
aucun programme équivalent de longueur ≤ m (sous-approximation saine).

Références :
- bitwuzla/bitwuzla : champion SMT-COMP QF_BV.
- google/souper : synthèse par solveur avec contre-exemples (CEGIS).
- AliveToolkit/alive2 : sémantique bit-précise et gestion des shifts.
"""

import time

from ir import (MASK, SHIFTS, ICMPS, SELECT, OPS, base_tests,
                prog_on_tests, shift_amt, op_cost)

MAX_CEX_ITER = 24


class Bz:
    """Contexte Bitwuzla minimal (TermManager + options + helpers)."""

    def __init__(self, timeout_s=600):
        import bitwuzla
        self.mod = bitwuzla
        self.tm = bitwuzla.TermManager()
        opts = bitwuzla.Options()
        try:
            opts.set(bitwuzla.Option.PRODUCE_MODELS, True)
        except Exception:
            pass
        # Timeout par check-sat en ms. Selon la version de bitwuzla, l'option
        # s'appelle TIMEOUT ou TIME_LIMIT_PER — les deux sont tentées, et un
        # échec est signalé (jamais avalé silencieusement : un timeout ignoré
        # fait déborder tout le budget du pipeline).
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
        self.sort = self.tm.mk_bv_sort(64)
        self.bsort = self.tm.mk_bv_sort(1)
        self.K = bitwuzla.Kind

    def val(self, v):
        return self.tm.mk_bv_value(self.sort, str(v & MASK), 10)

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
        # SMT-LIB : shift de montant >= 64 → 0 (pas de mod 64). Avec n < 64,
        # 64-n ∈ [1..64] reste correct (n=0 → shr par 64 = 0 → rotl = a).
        return self.or_(self.shl(a, n), self.shr(a, self.sub(self.val(64), n)))
    def rotr(self, a, n):
        return self.or_(self.shr(a, n), self.shl(a, self.sub(self.val(64), n)))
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
        """Parsing robuste d'une valeur de modèle (#b/#x/#o/décimal/signé)."""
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
        return (-r if neg else r) & MASK

    def bool_value(self, t):
        v = self.bz.get_value(t)
        s = (v.str() if hasattr(v, "str") else str(v)).strip()
        return s == "true"


def prog_to_bz(ctx, prog, consts, n_inputs, X, Y):
    """Évalue un programme IR dans Bitwuzla sur x, y SYMBOLIQUES.
    Miroir exact de ir.prog_on_tests / engine (sémantique Z/2^64)."""
    n_base = n_inputs + len(consts)
    regs = [X] + ([Y] if n_inputs == 2 else [])
    for c in consts:
        regs.append(ctx.val(c))
    for inst in prog:
        op, r1, r2, r3 = inst[0], inst[1], inst[2], inst[3]
        a, b = regs[r1], regs[r2]
        if op in SHIFTS:
            amt = shift_amt(inst, consts, n_inputs)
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
                      spec_consts=None):
    """Équivalence COMPLÈTE sur x symbolique : (True, None) si prouvée
    (UNSAT), sinon (False, (cex_x, cex_y)). Les constantes du candidat et de
    la spec sont indépendantes (spec_consts=None → mêmes constantes)."""
    spec_consts = consts if spec_consts is None else spec_consts
    ctx = Bz(timeout_s)
    X = ctx.const("x")
    Y = ctx.const("y")
    cand = prog_to_bz(ctx, cand_prog, consts, n_inputs, X, Y)
    targ = prog_to_bz(ctx, spec_prog, spec_consts, n_inputs, X, Y)
    ctx.assert_(ctx.not_(ctx.eq(cand, targ)))
    res = ctx.check()
    if res == "UNSAT":
        return (True, None)
    if res == "SAT":
        return (False, (ctx.value_of(X), ctx.value_of(Y) if n_inputs == 2 else 0))
    return (False, None)


def _ite_chain(ctx, pairs, default):
    """ite(s0, v0, ite(s1, v1, ... default)) — chaîne de sélection one-hot."""
    cur = default
    for sel, val in reversed(pairs):
        cur = ctx.ite(sel, val, cur)
    return cur


def _onehot(ctx, name, n):
    return [ctx.bool_const(f"{name}_{j}") for j in range(n)]


def _exactly_one(ctx, sels):
    # au moins un
    acc = sels[0]
    for s in sels[1:]:
        acc = ctx.or_b(acc, s)
    # au plus un : ¬(si ∧ sj)
    for i in range(len(sels)):
        for j in range(i + 1, len(sels)):
            ctx.assert_(ctx.or_b(ctx.not_(sels[i]), ctx.not_(sels[j])))
    ctx.assert_(acc)


def _solve_length(ctx, m, n_base, n_inputs, consts, reg_vals, target_vals,
                  n_points, cost_cap=None):
    """Encode et résout la synthèse de m instructions sur n_points points.
    cost_cap : contrainte Σ coûts < cost_cap dans le solveur (style souper) —
    tout modèle SAT est alors automatiquement strictement moins cher.
    Retourne (prog | None, status)."""
    K = ctx.K
    n_ops = len(OPS)
    ops_by_name = {op: k for k, op in enumerate(OPS)}

    op_sels = []
    r1_sels = []
    r2_sels = []
    r3_sels = []
    for i in range(m):
        cur = n_base + i
        op_sels.append(_onehot(ctx, f"op{i}", n_ops))
        r1_sels.append(_onehot(ctx, f"a{i}", cur))
        r2_sels.append(_onehot(ctx, f"b{i}", cur))
        r3_sels.append(_onehot(ctx, f"c{i}", cur))
        _exactly_one(ctx, op_sels[i])
        _exactly_one(ctx, r1_sels[i])
        _exactly_one(ctx, r2_sels[i])
        # r3 : pas de exactly-one (formule plus petite) — la chaîne ite et le
        # décodage first-true restent cohérents ; l'au-plus-un des conflits
        # select r2≠r3 est imposé plus bas.

    # Contrainte de coût total (google/souper) : Σ_i Σ_k cost_k·op_sel[i][k] <
    # cost_cap. Les sélecteurs sont one-hot → somme exacte de ITE coût/0.
    if cost_cap is not None:
        cost_terms = []
        for i in range(m):
            for k, op in enumerate(OPS):
                if op_cost(op):
                    cost_terms.append(
                        ctx.ite(op_sels[i][k], ctx.val(op_cost(op)), ctx.zero()))
        if cost_terms:
            total = cost_terms[0]
            for t in cost_terms[1:]:
                total = ctx.add(total, t)
            ctx.assert_(ctx.ult(total, ctx.val(cost_cap)))

    shift_names = [ops_by_name[s] for s in SHIFTS]
    icmp_names = [ops_by_name[s] for s in ICMPS]
    noshar_names = [ops_by_name[s] for s in ("xor", "sub", "and", "or")]
    select_k = ops_by_name[SELECT]
    const_regs = list(range(n_inputs, n_base))

    for i in range(m):
        cur = n_base + i
        # shifts : r2 doit être un registre constant
        shift_any = None
        for k in shift_names:
            shift_any = op_sels[i][k] if shift_any is None else ctx.or_b(shift_any, op_sels[i][k])
        r2_is_const = None
        for j in const_regs:
            r2_is_const = r2_sels[i][j] if r2_is_const is None else ctx.or_b(r2_is_const, r2_sels[i][j])
        if shift_any is not None and r2_is_const is not None:
            ctx.assert_(ctx.imply(shift_any, r2_is_const))
        # icmp : r1 ≠ r2
        icmp_any = None
        for k in icmp_names:
            icmp_any = op_sels[i][k] if icmp_any is None else ctx.or_b(icmp_any, op_sels[i][k])
        if icmp_any is not None:
            for j in range(cur):
                ctx.assert_(ctx.imply(icmp_any,
                                      ctx.or_b(ctx.not_(r1_sels[i][j]), ctx.not_(r2_sels[i][j]))))
        # xor/sub/and/or : r1 ≠ r2 (évite les dégénérés triviaux)
        noshar_any = None
        for k in noshar_names:
            noshar_any = op_sels[i][k] if noshar_any is None else ctx.or_b(noshar_any, op_sels[i][k])
        if noshar_any is not None:
            for j in range(cur):
                ctx.assert_(ctx.imply(noshar_any,
                                      ctx.or_b(ctx.not_(r1_sels[i][j]), ctx.not_(r2_sels[i][j]))))
        # select : condition booléenne (valeur dans {0,1}) impossible à
        # connaître en général → contrainte retirée (le décodage est vérifié
        # par le juge complet) ; on impose r2 ≠ r3 et r3 non vide.
        r3_any = None
        for j in range(cur):
            r3_any = r3_sels[i][j] if r3_any is None else ctx.or_b(r3_any, r3_sels[i][j])
        ctx.assert_(ctx.imply(op_sels[i][select_k], r3_any))
        for j in range(cur):
            ctx.assert_(ctx.imply(op_sels[i][select_k],
                                  ctx.or_b(ctx.not_(r2_sels[i][j]), ctx.not_(r3_sels[i][j]))))

    # Valeurs par point de test
    for t in range(n_points):
        # registres concrets pour ce point
        rvals = reg_vals[t]
        for i in range(m):
            cur = n_base + i
            r1v = _ite_chain(ctx, [(r1_sels[i][j], rvals[j]) for j in range(cur)], ctx.zero())
            r2v = _ite_chain(ctx, [(r2_sels[i][j], rvals[j]) for j in range(cur)], ctx.zero())
            r3v = _ite_chain(ctx, [(r3_sels[i][j], rvals[j]) for j in range(cur)], ctx.zero())
            amt = _ite_chain(ctx, [(r2_sels[i][j], ctx.val(consts[j - n_inputs] & 63))
                                   for j in const_regs], ctx.zero())
            terms = []
            for k, op in enumerate(OPS):
                if op in SHIFTS:
                    f = {"shl": ctx.shl, "ashr": ctx.ashr, "lshr": ctx.shr,
                         "rotl": ctx.rotl, "rotr": ctx.rotr}[op]
                    terms.append((op_sels[i][k], f(r1v, amt)))
                elif op in ICMPS:
                    if op == "icmpeq":
                        c = ctx.eq(r1v, r2v)
                    elif op == "icmpult":
                        c = ctx.ult(r1v, r2v)
                    else:
                        c = ctx.slt(r1v, r2v)
                    terms.append((op_sels[i][k], ctx.ite(c, ctx.one(), ctx.zero())))
                elif op == SELECT:
                    terms.append((op_sels[i][k],
                                  ctx.ite(ctx.not_(ctx.eq(r1v, ctx.zero())), r2v, r3v)))
                else:
                    f = {"add": ctx.add, "sub": ctx.sub, "mul": ctx.mul,
                         "xor": ctx.xor, "and": ctx.and_, "or": ctx.or_}[op]
                    terms.append((op_sels[i][k], f(r1v, r2v)))
            tmp = _ite_chain(ctx, terms, ctx.zero())
            rvals.append(tmp)
        ctx.assert_(ctx.eq(rvals[-1], target_vals[t]))

    status = ctx.check()
    if status != "SAT":
        return (None, status)

    def sel_index(sels):
        for j, s in enumerate(sels):
            if ctx.bool_value(s):
                return j
        return 0

    prog = []
    for i in range(m):
        op = OPS[sel_index(op_sels[i])]
        r1 = sel_index(r1_sels[i])
        r2 = sel_index(r2_sels[i])
        r3 = sel_index(r3_sels[i])
        amt = shift_amt((op, r1, r2, r3, 0), consts, n_inputs) if op in SHIFTS else 0
        prog.append((op, r1, r2, r3, amt))
    return (prog, "SAT")


def smt_synthesize(spec_prog, consts, n_inputs, max_instrs=6,
                   max_points=32, time_budget=600, cost_cap=None, verbose=True):
    """Synthèse CEGIS par SMT. Retourne (prog | None, cost).

    cost_cap : si fourni, seuls les programmes de coût STRICTEMENT inférieur
    sont acceptés (m-instructions coûtent ≥ m → on s'arrête au-delà).
    Les points de test partent de la base (16 edge cases) et s'enrichissent
    des contre-exemples Bitwuzla. La vérification finale est l'équivalence
    symbolique COMPLÈTE (x symbolique) — jamais les seuls points."""
    t_start = time.time()
    tests = list(base_tests(n_inputs))
    cex_seen = set()
    for m in range(1, max_instrs + 1):
        if cost_cap is not None and m >= cost_cap:
            break  # m instructions coûtent au minimum m → jamais strictement moins
        while True:
            remaining = time_budget - (time.time() - t_start)
            if remaining < 2:
                return (None, 0, "TIMEOUT")
            target_vals = prog_on_tests(spec_prog, consts, n_inputs, tests)
            ctx = Bz(timeout_s=max(1.0, remaining))
            reg_vals = []
            for (x, y) in tests:
                row = [ctx.val(x)] + ([ctx.val(y)] if n_inputs == 2 else [])
                row += [ctx.val(c) for c in consts]
                reg_vals.append(row)
            tvals = [ctx.val(v) for v in target_vals]
            prog, status = _solve_length(ctx, m, n_inputs + len(consts), n_inputs,
                                         consts, reg_vals, tvals, len(tests),
                                         cost_cap=cost_cap)
            if status == "UNKNOWN":
                # V13.2 : UNKNOWN (budget solveur / indéterminé) n'est PAS une
                # preuve d'absence de programme — arrêt honnête de l'étage.
                if verbose:
                    print("      ⏱ SMT UNKNOWN (budget/indéterminé) — "
                          "recherche SMT incomplète, aucun candidat cru")
                return (None, 0, "UNKNOWN")
            if status == "UNSAT":
                break  # aucun programme de longueur m sur ces points → m+1
            ok, cex = symbolic_equiv_ir(
                prog, spec_prog, consts, n_inputs,
                timeout_s=max(1.0, time_budget - (time.time() - t_start)))
            cost = sum(op_cost(p[0]) for p in prog)
            if ok and cost_cap is not None and cost >= cost_cap:
                continue  # équivalent mais pas assez cher → longueur suivante
            if ok:
                if verbose:
                    print(f"      ★ SMT : programme de {m} instr. (coût {cost}) "
                          f"prouvé équivalent en {time.time() - t_start:.1f}s")
                return (prog, cost, "FOUND")
            if cex is None or cex in cex_seen or len(tests) >= max_points:
                break  # bloqué : passer à la longueur supérieure
            cex_seen.add(cex)
            tests.append(cex)
            if verbose:
                print(f"      ↻ CEX SMT x=0x{cex[0]:016x}"
                      + (f" y=0x{cex[1]:016x}" if n_inputs == 2 else ""))
    return (None, 0, "NO_CANDIDATE")
