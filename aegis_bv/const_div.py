"""V25 — Division et modulo entiers non signés par constante.

Technique (Granlund-Montgomery, « Division by Invariant Integers using
Multiplication » ; Hacker's Delight ch. 10-9) : remplacer `x / d` (udiv,
coût 20) et `x % d` (urem, coût 20) par `mulhu` + décalages/additions
(coût 6 à 15), pour un diviseur CONSTANT d sur 8/16/32/64 bits.

Deux schémas, tous deux validés par la condition exacte ci-dessous :
- « simple »    : q = (x * M) >> (w + s),  M = ceil(2^(w+s)/d) < 2^w
- « increment » (M >= 2^w) : t = mulhu(x, M - 2^w) ; t += (x - t) >> 1 ;
  q = t >> (s - 1). La chaîne est une identité algébrique exacte :
  floor(x*M/2^(w+s)) = floor((x + mulhu(x, M-2^w)) / 2^s).

Condition exacte de validité (dérivée rigoureusement puis validée
exhaustivement en w=8 sur tous les (d, x), et par échantillonnage large en
w=12/16/32/64, modes simple ET increment) : en posant e = M*d - 2^(w+s),
q0 = (2^w-1)//d, r = (2^w-1) mod d, q1 = (2^w-d)//d, le schéma est correct
pour tout x < 2^w si et seulement si
    r*M + e*q0 < 2^(w+s)   ET   (d-1)*M + e*q1 < 2^(w+s).
(qmax(t) = (2^w-1-t)//d ne prend que DEUX valeurs sur t ∈ [0, d) ; les deux
candidats ci-dessus sont les maxima de ces deux groupes — d'où le test O(1).)

Pouvoirs de 2 (largeurs 8..128) : x / 2^k → lshr k ; x % 2^k → and (2^k - 1).
d = 1 : udiv → copie, urem → 0. d = 0 : AUCUNE réécriture (fail-closed — la
division par zéro reste telle quelle). d ≥ ~0.85·2^w : pas de magic
représentable → aucune réécriture (honnête).

Ce module n'est qu'un GÉNÉRATEUR : tout candidat est intégralement re-vérifié
par les oracles du pipeline (diff_check + Bitwuzla + Lean 4 bv_decide +
#print axioms) comme ceux des autres étages. Jamais un juge.
"""

import random
from functools import lru_cache

from ir import MASK, prog_cost, prog_on_tests

MAGIC_WIDTHS = (8, 16, 32, 64)                     # mulhu émissible <= 64
POW2_WIDTHS = tuple(8 * k for k in range(1, 17))   # 8..128 : lshr/and


@lru_cache(maxsize=None)
def magic_udiv(d, w):
    """Magic exact pour d non puissance de 2, 2 <= d < 2^w.

    Retourne (m, s, mode) avec mode ∈ {"simple", "increment"}, ou None.
    Purement déterministe en (d, w) : mémoïsé (tuples immuables) — appelé
    par synthesize ET verify_rewrites_exact pour chaque diviseur.
    """
    if w not in MAGIC_WIDTHS or d < 2 or d >= (1 << w):
        return None
    if d & (d - 1) == 0:
        return None  # puissance de 2 : traitée par le chemin lshr/and
    M2 = 1 << w
    q0, r = divmod(M2 - 1, d)
    q1 = (M2 - d) // d
    for s in range(1, w):
        N = w + s
        m = ((M2 << s) + d - 1) // d
        if m >= (M2 << 1):
            return None  # m croît avec s : plus jamais représentable
        e = m * d - (1 << N)
        if r * m + e * q0 < (1 << N) and (d - 1) * m + e * q1 < (1 << N):
            return (m, s, "simple" if m < M2 else "increment")
    return None


def _div_by_magic(x, d, w, magic):
    """Évaluation de référence du schéma (miroir exact de l'IR émis)."""
    m, s, mode = magic
    mm = (1 << w) - 1
    if mode == "simple":
        return ((x * m) >> (w + s)) & mm
    t = (x * (m - (1 << w))) >> w              # mulhu(x, m - 2^w)
    t = (t + ((x - t) >> 1)) & mm
    return t >> (s - 1)


def _self_test(d, w, magic):
    """Contre-preuve différentielle locale du magic (points critiques +
    aléatoire). Génération seulement — le pipeline revalide par Bitwuzla +
    Lean 4 — mais elle protège `magic_udiv` contre toute régression."""
    rng = random.Random((d << 8) ^ w)
    pts = [0, 1, 2, d - 1, d, d + 1, (1 << w) - 1, (1 << w) - 2,
           (1 << (w - 1)), (1 << (w - 1)) - 1]
    pts += [rng.randrange(1 << w) for _ in range(64)]
    for x in pts:
        x &= (1 << w) - 1
        if x // d != _div_by_magic(x, d, w, magic):
            return False
    return True


def magic_condition_ok(d, w, m, s):
    """Condition exacte de complétude re-démontrée indépendamment du magic
    proposé (oracle Python exact : vaut pour TOUT x < 2^w, pas un échantillon).

    C'est la même condition que la docstring du module ; la re-vérifier ici
    protège contre toute régression de `magic_udiv` : un magic qui ne la
    satisfait pas est refusé par l'oracle, jamais certifié.
    """
    N = w + s
    M2 = 1 << w
    q0, r = divmod(M2 - 1, d)
    q1 = (M2 - d) // d
    e = m * d - (1 << N)
    return r * m + e * q0 < (1 << N) and (d - 1) * m + e * q1 < (1 << N)


EXHAUSTIVE_WIDTH = 20  # 2^20 évaluations : vérification exhaustive intégrale


@lru_cache(maxsize=None)
def _synthesize_cached(spec_prog, consts, n_inputs, width):
    """Plan constdiv re-dérivé par `synthesize`, mémoïsé par clé immuable.

    `verify_rewrites_exact` re-dérive le plan PAR DESIGN (contrôle
    structurel indépendant du candidat) mais `synthesize` est une fonction
    pure : pour une même spec, le plan est identique à chaque appel — on
    évite de le recalculer pour chaque candidat testé. Clé convertie en
    tuples hachables ; les listes d'entrée ne sont JAMAIS mutées par
    synthesize (lecture seule), le résultat (prog, consts) reste un tuple
    reconstruit à chaque miss.

    Perf : appelé par l'oracle 1 du pipeline pour CHAQUE candidat constdiv.
    """
    plan = synthesize(list(spec_prog), list(consts), n_inputs, width=width)
    if plan is None:
        return None
    prog, csts, cost = plan
    return (tuple(prog), tuple(csts), cost)


def verify_rewrites_exact(spec_prog, consts, cand_prog, cand_consts, n_inputs,
                          width):
    """Oracle exact pour les candidats constdiv : re-dérive le plan de
    réécriture (déterministe), puis prouve chaque réécriture udiv/urem
    ARITHMÉTIQUEMENT pour tout x < 2^w (condition de Granlund-Montgomery
    re-checkée + balayage exhaustif jusqu'à 2^20).

    Retourne True ssi le candidat est STRUCTURELLEMENT identique à la spec
    hors nœuds udiv/urem ET chaque réécriture est exacte pour tout x. C'est
    une preuve complète (plus forte qu'une équivalence bit-blastée : les
    instances mulhu-vs-udiv ≥ 32 bits font timeout de Bitwuzla comme de
    bv_decide — mesuré, cf. CI diag) ; le juge Lean final re-prouve
    ensuite le théorème entier indépendamment (transfert toNat + omega).
    """
    if width not in POW2_WIDTHS:
        return False
    plan = _synthesize_cached(tuple(spec_prog), tuple(consts), n_inputs, width)
    if plan is None:
        return False
    recheck_prog, recheck_consts, _cost = plan
    # _synthesize_cached retourne des tuples : comparer élément par élément
    # avec le candidat (listes) — `list != tuple` serait toujours vrai.
    if list(recheck_prog) != cand_prog or list(recheck_consts) != cand_consts:
        return False
    pl = _Plan(consts, n_inputs, width)
    divisors = []
    for inst in spec_prog:
        op, r2 = inst[0], inst[1 + 1]
        if op in ("udiv", "urem") and isinstance(r2, int) \
                and pl.n_inputs <= r2 < pl.n_base:
            d = pl.old_consts[r2 - pl.n_base] & pl.mask
            if d > 1:
                divisors.append(d)
    for d in set(divisors):
        if d & (d - 1) == 0 or d == 1:
            continue  # lshr/and et d=1 : exacts par construction
        magic = magic_udiv(d, width)
        if magic is None:
            return False
        m, s, _mode = magic
        if not magic_condition_ok(d, width, m, s):
            return False
        if width <= EXHAUSTIVE_WIDTH:
            # Perf : `_div_by_magic` est DÉROULÉE dans la boucle — un appel
            # de fonction + re-déballage du magic par point dominait le
            # balayage (65 536 points à w=16, appelé pour chaque candidat
            # constdiv). Miroir EXACT de `_div_by_magic`, rien d'autre.
            mm = (1 << width) - 1
            mmag, ss, mode = magic
            if mode == "simple":
                wshift = width + ss
                for x in range(1 << width):
                    if x // d != ((x * mmag) >> wshift) & mm:
                        return False
            else:
                mmw = mmag - (1 << width)
                sm1 = ss - 1
                for x in range(1 << width):
                    t = (x * mmw) >> width
                    t = (t + ((x - t) >> 1)) & mm
                    if x // d != t >> sm1:
                        return False
    return True


def lean_nat_facts(spec_prog, consts, n_inputs, width, var="x"):
    """Lemmes et strips `have … := by omega` / `try rw` du chemin nat du
    juge Lean (constdiv).

    Déduit, pour chaque udiv/urem à diviseur constant de la spec, les faits
    arithmétiques du schéma émis — à partir des MÊMES conditions que
    `synthesize` (magic_udiv + condition de Granlund re-checkée).
    0.4.9 — schéma restructuré autour des DEUX formes omega validées en CI
    (div_0/4/6 verts, run 49236711474) :
    - S1 (hst) : `(x*M/W) % W = x*M/W` — mod d'un terme de division ;
    - S2 (hQ)  : `(x*M/W)/2^s = x/d` — cœur Granlund-Montgomery.
    Le reste est fermé SANS omega lourd :
    - udiv simple    : S1 seul, le but final EST S2 (div_0, validé CI) ;
    - urem simple    : S1 + S2 réécrits sur le but, puis décomposition
      euclidienne `Nat.div_add_mod` + réassociation linéaire (omega
      trivial) + `Nat.add_mul_mod_self_left/right` (remplace le pont
      hin/hcl dont l'omega échouait en CI sur d ≥ 5) ;
    - udiv/urem increment : S1 + bornes (hT1/hst2/hT2/hst3) + S2 cœur,
      avec le fait euclidien hdm en hypothèse supplémentaire de S2 ;
    - urem pow2      : hmask (have, `Nat.and_two_pow_sub_one_eq_mod`) ;
    - udiv pow2, d=1 : aucun fait.
    Les strips sont réécrits sur le but (`try rw`) — omega ignore une
    égalité laissée en hypothèse (diag passe 8). Retourne la liste des
    lignes de tactique, ou None si le chemin ne s'applique pas.
    """
    if n_inputs != 1 or width not in POW2_WIDTHS:
        return None
    n_base = 1 + len(consts)
    mask = (1 << width) - 1
    facts, seen = [], set()
    for inst in spec_prog:
        op, r1, r2 = inst[0], inst[1], inst[2]
        if op not in ("udiv", "urem"):
            continue
        if not (n_inputs <= r2 < n_base):
            continue
        d = consts[r2 - n_base] & mask
        if d <= 1:
            continue
        if d & (d - 1) == 0:
            if op != "urem":
                continue
            k = d.bit_length() - 1
            line = (f"have hmask{d} : {var}.toNat &&& {d - 1} = "
                    f"{var}.toNat % {d} := by\n"
                    f"  have hd{d} : ({d - 1} : Nat) = 2 ^ {k} - 1 "
                    f":= by decide\n"
                    f"  rw [hd{d}, Nat.and_two_pow_sub_one_eq_mod]\n"
                    f"  try omega")
        else:
            magic = magic_udiv(d, width)
            if magic is None:
                return None
            m, s, mode = magic
            if not magic_condition_ok(d, width, m, s):
                return None
            W = 1 << width
            c = f"({var}.toNat * {m} / {W})"
            if mode == "simple":
                if op == "udiv":
                    continue
                # 0.5.1 — schéma calé sur le but post-simp RÉEL (diag CI
                # trace_state) : le candidat urem donne
                # `(x + (f % W / 2^s * (W-d)) % W) % W = x % d` où
                # f = x*M/W — le produit est ENVELOPPÉ d'un `% W` (congruence
                # toNat_mul), les ponts hsp/add_mul_mod de 0.4.9 ne matchaient
                # JAMAIS et l'omega final sur le but entier produisait un
                # terme trop profond pour le kernel. Fermeture : hst0 (strip
                # auto, f % W → f), rw hQ (f / 2^s → x/d), puis omega sur le
                # résiduel linéaire petit avec hdm (x = d*q + r).
                euc = (f"{d} * ({var}.toNat / {d}) + {var}.toNat % {d}"
                       f" = {var}.toNat")
                # 0.5.1 — PAS de `try omega` en queue de bloc : inline, il
                # tournait avec le contexte gras (hst0 + hQ = atomes x*M/W
                # imbriqués) et son terme de preuve tuait le KERNEL
                # (« deep recursion », run 49413889011 — `try` n'attrape
                # pas une erreur kernel). La fermeture est faite par le
                # omega final du juge, APRÈS purge des faits (cf.
                # _fat_fact_names dans lean_judge) : contexte {hlt, hdm},
                # forme exacte de la sonde T1 (validée CI).
                line = "\n".join([
                    f"have hQ{d} : {c} / {2 ** s} = {var}.toNat / {d}"
                    f" := by omega",
                    f"try rw [hQ{d}]",
                    f"have hdm{d} : {euc} := Nat.div_add_mod {var}.toNat {d}",
                ])
            else:
                mp = m - W
                cc = f"({var}.toNat * {mp} / {W})"
                half = f"(({var}.toNat - {cc}) / 2)"
                core = f"({cc} + {half}) / {2 ** (s - 1)}"
                euc = (f"{d} * ({var}.toNat / {d}) + {var}.toNat % {d}"
                       f" = {var}.toNat")
                line = "\n".join([
                    f"have hdm{d} : {euc} := Nat.div_add_mod {var}.toNat {d}",
                    f"have hT1{d} : {cc} <= {var}.toNat := by omega",
                    f"have hst2{d} : ({W} - {cc} + {var}.toNat) % {W}"
                    f" = {var}.toNat - {cc} := by omega",
                    f"try rw [hst2{d}]",
                    f"have hT2{d} : {cc} + {half} < {W} := by omega",
                    f"have hst3{d} : ({cc} + {half}) % {W} = {cc} + {half}"
                    f" := by omega",
                    f"try rw [hst3{d}]",
                    f"have hQ{d} : {core} = {var}.toNat / {d} := by omega",
                    f"try rw [hQ{d}]",
                ])
        if line not in seen:
            seen.add(line)
            facts.append(line)
    return facts or None


class _Plan:
    """Plan de réécriture en une passe, registres symboliques.

    Durant l'émission, les références sont : ints pour les registres finaux
    (entrées, anciennes constantes), ("c", j) pour la j-ème NOUVELLE
    constante, ("t", i) pour le i-ème temps émis. L'assemblage final pose
    les nouvelles constantes juste après les anciennes, puis les temps :
    aucun collision possible, l'ordre SSA est préservé par construction.
    """

    def __init__(self, consts, n_inputs, width):
        self.width = width
        self.mask = MASK if width == 64 else (1 << width) - 1
        self.n_inputs = n_inputs
        self.old_consts = list(consts)
        self.n_base = n_inputs + len(consts)
        self.new_consts = []       # valeurs, dédupliquées
        self.body = []             # (op, refs..., r3, imm) symbolique
        self.rewrite_map = {}      # dest spec -> registre symbolique final
        self.rewrites = 0          # instructions réellement développées

    def const_reg(self, value):
        value &= self.mask
        for k, cv in enumerate(self.old_consts):
            if cv == (cv & self.mask) and (cv & self.mask) == value:
                return self.n_inputs + k
        for j, cv in enumerate(self.new_consts):
            if cv == value:
                return ("c", j)
        self.new_consts.append(value)
        return ("c", len(self.new_consts) - 1)

    def emit(self, op, r1, r2, r3=0, imm=0):
        dest = ("t", len(self.body))
        self.body.append((op, r1, r2, r3, imm))
        return dest

    def ref(self, r):
        if isinstance(r, tuple):
            return r
        return self.rewrite_map.get(r, r)

    def assemble(self):
        """Résout les placeholders et retourne (prog, consts)."""
        c_off = self.n_base
        t_off = self.n_base + len(self.new_consts)
        prog = []
        for op, r1, r2, r3, imm in self.body:
            refs = []
            for r in (r1, r2, r3):
                if isinstance(r, tuple):
                    refs.append(c_off + r[1] if r[0] == "c" else t_off + r[1])
                else:
                    refs.append(self.rewrite_map.get(r, r))
            prog.append((op, refs[0], refs[1], refs[2], imm))
        return prog, self.old_consts + self.new_consts


def _expand_udiv(pl, xr, dreg, d):
    """Émet le calcul de x // d, retourne le registre résultat (ou None)."""
    w = pl.width
    if d == 1:
        return xr
    if d & (d - 1) == 0:
        return pl.emit("lshr", xr, pl.const_reg(d.bit_length() - 1))
    magic = magic_udiv(d, w)
    if magic is None or not _self_test(d, w, magic):
        return None
    m, s, mode = magic
    mreg = pl.const_reg(m if mode == "simple" else m - (1 << w))
    t0 = pl.emit("mulhu", xr, mreg)
    if mode == "simple":
        return pl.emit("lshr", t0, pl.const_reg(s))
    t1 = pl.emit("sub", xr, t0)
    t2 = pl.emit("lshr", t1, pl.const_reg(1))
    t3 = pl.emit("add", t0, t2)
    return pl.emit("lshr", t3, pl.const_reg(s - 1))


def _expand_urem(pl, xr, dreg, d):
    """Émet x % d.

    d non puissance de 2 : `x + (2^w - d) * (x // d)` — identique à
    `x - (x // d) * d` modulo 2^w, mais SANS `sub` : la congruence Lean
    `BitVec.toNat_sub` sur un subtracteur composé fait récurer le noyau
    Lean 4 (« kernel deep recursion », diag passes 19-20), alors que les
    congruences add/mul sont bon marché.
    """
    if d == 1:
        return pl.const_reg(0)
    if d & (d - 1) == 0:
        return pl.emit("and", xr, pl.const_reg(d - 1))
    q = _expand_udiv(pl, xr, dreg, d)
    if q is None:
        return None
    nd = pl.emit("mul", q, pl.const_reg((1 << pl.width) - d))
    return pl.emit("add", xr, nd)


def synthesize(spec_prog, consts, n_inputs, width=64):
    """Réécrit les udiv/urem à diviseur constant du programme spec.

    Retourne (prog, consts, cost) ou None si aucun gain strict. Le programme
    émis est SSA (dest croissants, opérandes < dest) et se termine par le
    registre final ; les oracles du pipeline revalident l'équivalence.
    """
    if not spec_prog or width not in POW2_WIDTHS:
        return None
    pl = _Plan(consts, n_inputs, width)
    for i, inst in enumerate(spec_prog):
        op, r1, r2, r3, imm = inst[0], inst[1], inst[2], inst[3], inst[4]
        dest_old = pl.n_base + i
        r1n = pl.ref(r1)
        r2n = pl.ref(r2)
        r3n = pl.ref(r3)
        rewritten = False
        if op in ("udiv", "urem") and isinstance(r2n, int) \
                and pl.n_inputs <= r2n < pl.n_base:
            cval = pl.old_consts[r2n - pl.n_base]
            if cval != (cval & pl.mask):
                return None  # constante hors largeur : fail-closed
            d = cval & pl.mask
            if d > 0:
                if op == "udiv":
                    dest = _expand_udiv(pl, r1n, r2n, d)
                else:
                    dest = _expand_urem(pl, r1n, r2n, d)
                if dest is not None:
                    pl.rewrite_map[dest_old] = dest
                    rewritten = True
                    pl.rewrites += 1
        if not rewritten:
            pl.emit(op, r1n, r2n, r3n, imm)
            pl.rewrite_map[dest_old] = ("t", len(pl.body) - 1)
    if pl.rewrites == 0:
        return None  # aucune réécriture utile
    final_old = pl.n_base + len(spec_prog) - 1
    final_ref = pl.rewrite_map[final_old]
    if not isinstance(final_ref, tuple) or final_ref[0] == "c":
        # la dernière instruction s'est réduite à une copie ou à une
        # constante (ex. x / 1, x % 1) : matérialise le registre final
        # pour préserver la sortie du programme (prog non vide)
        pl.emit("or", final_ref, final_ref)
    new_prog, new_consts = pl.assemble()
    if prog_cost(new_prog) >= prog_cost(spec_prog):
        return None
    if not _differential(spec_prog, consts, new_prog, new_consts,
                         n_inputs, pl, width):
        return None
    return new_prog, new_consts, prog_cost(new_prog)


def _differential(spec_prog, consts, new_prog, new_consts, n_inputs, pl,
                  width):
    """Contre-preuve différentielle locale : points critiques autour de
    chaque diviseur + entrées aléatoires (génération seulement)."""
    divs = []
    for inst in spec_prog:
        if inst[0] in ("udiv", "urem") and pl.n_inputs <= inst[2] < pl.n_base:
            v = pl.old_consts[inst[2] - pl.n_base] & pl.mask
            if v:
                divs.append(v)
    rng = random.Random(0xA9C1)
    tests = [[rng.randrange(1 << width) for _ in range(n_inputs)]
             for _ in range(8)]
    for d in divs:
        for x in (0, 1, d - 1, d, d + 1, (1 << width) - 1,
                  (1 << (width - 1)), (1 << (width - 1)) - 1):
            tests.append([x] + [rng.randrange(1 << width)
                                for _ in range(n_inputs - 1)])
    want = prog_on_tests(spec_prog, consts, n_inputs, tests, width)
    got = prog_on_tests(new_prog, new_consts, n_inputs, tests, width)
    return want == got


def check_equiv(spec_prog, spec_consts, cand_prog, cand_consts, n_inputs,
                tests, width=64):
    """Évaluation différentielle locale (génération seulement — le pipeline
    revalide par Bitwuzla + Lean 4)."""
    want = prog_on_tests(spec_prog, spec_consts, n_inputs, tests, width)
    got = prog_on_tests(cand_prog, cand_consts, n_inputs, tests, width)
    return all(a == b for a, b in zip(want, got))


if __name__ == "__main__":
    for d in (3, 5, 7, 10, 100, 1000, 255):
        for w in MAGIC_WIDTHS:
            print(f"d={d} w={w} -> {magic_udiv(d, w)}")
