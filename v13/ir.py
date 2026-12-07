"""V13 — IR commun BitVec-64 (sémantique unique partagée par tous les étages).

Sémantique identique à Z/2^64, multi-entrées (x, y), Select/CMOV (condition:
registre quelconque, testé != 0), Icmp (eq/ult/slt -> 0/1), rotations, shifts à
quantité CONSTANTE (registre constant). Coûts : Mul = 5, tout le reste = 1.

Représentation d'un programme : liste d'instructions 5-tuples
    (op, r1, r2, r3, amt)
- op   : nom d'opération (chaîne, cf. OPS)
- r1   : registre opérande principal
- r2   : second opérande, ou indice de registre CONSTANT pour les shifts
- r3   : troisième opérande (select uniquement)
- amt  : quantité de shift effective (0 sinon) — redondance informative, la
         source de vérité est le registre constant r2.

Références (techniques reprises des projets cités dans le README) :
- google/souper : sémantique bit-précise des opérateurs LLVM.
- egraphs-good/egg : canonicalisation commutative.
- AliveToolkit/alive2 : gestion des shifts (masque & 63) et du signe.
"""

from dataclasses import dataclass

MASK = (1 << 64) - 1
SIGN = 1 << 63
SIGN_LIT = f"({SIGN} : BitVec 64)"

BINOPS = ("add", "sub", "mul", "xor", "and", "or")
SHIFTS = ("shl", "ashr", "lshr", "rotl", "rotr")
ICMPS = ("icmpeq", "icmpult", "icmpslt")
SELECT = "select"
OPS = BINOPS + SHIFTS + ICMPS + (SELECT,)
COMMUTATIVE = ("add", "mul", "xor", "and", "or")
# Ordonnancement par probabilité de succès : les idiomes bit-à-bit d'abord,
# Mul (coût 5, rarement optimal) et Select/Icmp en dernier.
OP_ORDER = ("xor", "add", "sub", "and", "or", "shl", "lshr", "ashr",
            "rotl", "rotr", "icmpeq", "icmpult", "icmpslt", "select", "mul")
OP_COST = {op: (5 if op == "mul" else 1) for op in OPS}
OP_ARITY = {op: (3 if op == SELECT else 2) for op in OPS}


def op_cost(op):
    return OP_COST[op]


def prog_cost(prog):
    return sum(OP_COST[p[0]] for p in prog)


def rotl64(x, s):
    s &= 63
    if s == 0:
        return x
    return ((x << s) | (x >> (64 - s))) & MASK


def ir_eval(op, a, b, c=0):
    """Sémantique de référence — un seul endroit, utilisé par tous les étages."""
    if op == "add":
        return (a + b) & MASK
    if op == "sub":
        return (a - b) & MASK
    if op == "mul":
        return (a * b) & MASK
    if op == "xor":
        return (a ^ b) & MASK
    if op == "and":
        return a & b
    if op == "or":
        return a | b
    s = b & 63
    if op == "shl":
        return (a << s) & MASK
    if op == "lshr":
        return a >> s
    if op == "ashr":
        return ((a - ((a >> 63) << 64)) >> s) & MASK
    if op == "rotl":
        return rotl64(a, s)
    if op == "rotr":
        return rotl64(a, (64 - s) & 63)
    if op == "icmpeq":
        return 1 if a == b else 0
    if op == "icmpult":
        return 1 if a < b else 0
    if op == "icmpslt":
        return 1 if (a ^ SIGN) < (b ^ SIGN) else 0
    if op == "select":
        return b if a != 0 else c
    raise ValueError(f"op inconnu: {op}")


def shift_amt(inst, consts, n_inputs):
    """Quantité effective d'un shift : registre constant r2 (source de vérité)."""
    idx = inst[2] - n_inputs
    if idx < 0 or idx >= len(consts):
        return 0
    return consts[idx] & 63


def prog_on_tests(prog, consts, n_inputs, tests):
    """Évalue le programme sur une liste de points de test (x, y)."""
    n_base = n_inputs + len(consts)
    regs = [[(t[i] if i < n_inputs else consts[i - n_inputs]) for t in tests]
            for i in range(n_base)]
    for inst in prog:
        op, r1, r2, r3 = inst[0], inst[1], inst[2], inst[3]
        if op in SHIFTS:
            amt = shift_amt(inst, consts, n_inputs)
            out = [ir_eval(op, regs[r1][t], amt) for t in range(len(tests))]
        elif op == SELECT:
            out = [ir_eval(op, regs[r1][t], regs[r2][t], regs[r3][t])
                   for t in range(len(tests))]
        else:
            out = [ir_eval(op, regs[r1][t], regs[r2][t]) for t in range(len(tests))]
        regs.append(out)
    return regs[-1]


def parse_spec_ir(text):
    """Parse une spec IR compacte : "sub:0,2;and:0,3;xor:0,4".
    Champs optionnels : op:r1,r2[,r3] — les shifts utilisent r2 = registre const."""
    prog = []
    for part in text.strip().split(";"):
        part = part.strip()
        if not part:
            continue
        op, _, rest = part.partition(":")
        op = op.strip().lower()
        if op not in OPS:
            raise ValueError(f"opération inconnue dans la spec : {op!r}")
        fields = [int(f) for f in rest.split(",")] if rest.strip() else []
        while len(fields) < 3:
            fields.append(0)
        prog.append((op, fields[0], fields[1], fields[2], 0))
    return prog


def spec_to_lean(spec_prog, consts, n_inputs):
    """Émet la définition Lean de la spec (miroir exact de prog_to_lean)."""
    return prog_to_lean(spec_prog, consts, n_inputs)


@dataclass(frozen=True)
class LeanConfig:
    """Styles d'émission Lean — immuable, passée localement (V13, chantier 4).
    Aucune variable globale mutable : sûr sous multiprocessing spawn (Windows/macOS).
    use_sshr=False par défaut : `BitVec.sshiftRight` de Lean 4.28 n'est PAS un
    ashr (vérifié expérimentalement : x=-1 → 0x7FFF..F) — la formule portable
    ((x >>> amt) ||| (msb ? masque : 0)) est la seule sémantiquement correcte."""
    use_slt: bool = True    # IcmpSlt : BitVec.slt a b (vérifié correct en 4.28)
    use_sshr: bool = False  # Ashr : formule portable (l'API sshiftRight est fausse)


DEFAULT_LEAN_CONFIG = LeanConfig()


def prog_to_lean(prog, consts, n_inputs, cfg=None):
    """Émission Lean d'un programme IR — chaîne d'expressions nommées.
    (Déplacé ici pour que moteur, synthèse et judge partagent UNE émission.)"""
    cfg = cfg or DEFAULT_LEAN_CONFIG
    names = ["x"]
    if n_inputs == 2:
        names.append("y")
    for c in consts:
        names.append(f"({c & MASK} : BitVec 64)")
    for inst in prog:
        op, r1, r2, r3 = inst[0], inst[1], inst[2], inst[3]
        a, b = names[r1], names[r2]
        if op in SHIFTS:
            amt = shift_amt(inst, consts, n_inputs)
            if op == "shl":
                e = f"({a} <<< {amt})"
            elif op == "lshr":
                e = f"({a} >>> {amt})"
            elif op == "ashr":
                if cfg.use_sshr:
                    e = f"(BitVec.sshiftRight {a} {amt})" if amt else a
                else:
                    # repli portable : ashr(a, amt) = lshr | (msb ? masque : 0)
                    hi = ((MASK << (64 - amt)) & MASK) if amt else 0
                    e = (f"((({a}) >>> {amt}) ||| "
                         f"(if ({a} >>> 63) = (1 : BitVec 64) then ({hi} : BitVec 64) "
                         f"else (0 : BitVec 64)))") if amt else a
            elif op == "rotl":
                e = f"((({a}) <<< {amt}) ||| ({a} >>> {64 - amt}))" if amt else a
            else:
                e = f"((({a}) >>> {amt}) ||| ({a} <<< {64 - amt}))" if amt else a
        elif op == SELECT:
            # sémantique IR : a ≠ 0 → r2, a = 0 → r3 (miroir de ir_eval)
            e = f"(if {a} = (0 : BitVec 64) then {names[r3]} else {names[r2]})"
        elif op == "icmpeq":
            e = f"(if {a} = {b} then (1 : BitVec 64) else (0 : BitVec 64))"
        elif op == "icmpult":
            e = f"(if {a} < {b} then (1 : BitVec 64) else (0 : BitVec 64))"
        elif op == "icmpslt":
            if cfg.use_slt:
                e = f"(if BitVec.slt {a} {b} then (1 : BitVec 64) else (0 : BitVec 64))"
            else:
                # repli portable : slt a b  <=>  ult (a ^ sign) (b ^ sign)
                e = (f"(if ({a} ^^^ {SIGN_LIT}) < ({b} ^^^ {SIGN_LIT}) "
                     f"then (1 : BitVec 64) else (0 : BitVec 64))")
        else:
            sym = {"add": "+", "sub": "-", "mul": "*", "xor": "^^^",
                   "and": "&&&", "or": "|||"}[op]
            e = f"({a} {sym} {b})"
        names.append(e)
    return names[-1]


# ── Known-Bits (style souper) : propagation à travers un programme ──

def kb_const(c):
    return (~c) & MASK, c & MASK


def kb_shift(op, z1, o1, amt):
    amt &= 63
    if op == "shl":
        if amt == 0:
            return z1, o1
        return ((z1 << amt) | ((1 << amt) - 1)) & MASK, (o1 << amt) & MASK
    if op == "lshr":
        if amt == 0:
            return z1, o1
        return ((z1 >> amt) | (((1 << amt) - 1) << (64 - amt))) & MASK, o1 >> amt
    if op == "ashr":
        return 0, 0
    return rotl64(z1, amt), rotl64(o1, amt)


def kb_op(op, kz, ko, r1, r2, r3):
    z1, o1, z2, o2 = kz[r1], ko[r1], kz[r2], ko[r2]
    if op == "and":
        return (z1 | z2) & MASK, o1 & o2
    if op == "or":
        return z1 & z2, (o1 | o2) & MASK
    if op == "xor":
        return ((z1 & z2) | (o1 & o2)) & MASK, ((z1 & o2) | (o1 & z2)) & MASK
    if op in ICMPS:
        return MASK ^ 1, 0
    if op == SELECT:
        return (z2 & kz[r3]) & MASK, o2 & ko[r3]
    if op in ("add", "sub"):
        return ((z1 & z2) | (o1 & o2)) & 1, ((z1 & o2) | (o1 & z2)) & 1
    return 0, 0


def prog_known_bits(prog, consts, n_inputs):
    """Propage les known-bits à travers la spec : (kbz, kbo) du résultat final."""
    n_base = n_inputs + len(consts)
    kz = [0] * n_base
    ko = [0] * n_base
    for i, c in enumerate(consts):
        kz[n_inputs + i], ko[n_inputs + i] = kb_const(c)
    for inst in prog:
        op, r1, r2, r3 = inst[0], inst[1], inst[2], inst[3]
        if op in SHIFTS:
            amt = shift_amt(inst, consts, n_inputs)
            z, o = kb_shift(op, kz[r1], ko[r1], amt)
        else:
            z, o = kb_op(op, kz, ko, r1, r2, r3)
        kz.append(z)
        ko.append(o)
    return kz[-1], ko[-1]


def base_tests(n_inputs):
    """16 vecteurs de base (edge cases) — communs à tous les étages."""
    b1 = [0, 1, 2, 3, 7, 15, 31, 63, 0x5555555555555555, 0xAAAAAAAAAAAAAAAA,
          0x7FFFFFFFFFFFFFFF, 0x8000000000000000, 0xFFFFFFFFFFFFFFFF,
          0x123456789ABCDEF0, 0xFEDCBA9876543210, 0x00000000FFFFFFFF]
    if n_inputs == 1:
        return [(x, 0) for x in b1]
    b2 = [(0, 0), (0, 1), (1, 0), (1, 1), (0, MASK), (MASK, 0), (MASK, MASK),
          (3, 7), (7, 3), (0x7FFFFFFFFFFFFFFF, 0x8000000000000000),
          (0x8000000000000000, 0x7FFFFFFFFFFFFFFF), (0x123456789ABCDEF0, 0xFEDCBA9876543210),
          (0xFEDCBA9876543210, 0x123456789ABCDEF0), (63, 1), (1, 63),
          (0x5555555555555555, 0xAAAAAAAAAAAAAAAA)]
    return b2
