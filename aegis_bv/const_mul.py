"""V19.1 — Multiplication par constante : chaînes addition/soustraction/décalage.

Technique (Hacker's Delight ch. 10-2, ADD/SUB chains ; référence croisée
LLVM `TargetTransformInfo` / Souper const-mul rewrite) : remplacer
`x * C` (coût 5) par une séquence shl/add/sub (coût 1 par instruction)
qui construit le coefficient C depuis 1.

Le coefficient évolue dans Z/2^w exactement comme la valeur `(c·x) mod 2^w`
dans le programme : add/sub/shl sont des opérations d'anneau compatibles avec
l'arithmétique modulaire, donc une chaîne de coefficients prouvée sur les
coefficients l'est sur TOUTES les entrées x (l'équivalence finale reste
vérifiée par les oracles du pipeline — Bitwuzla + Lean 4 — comme tout
candidat ; ce module n'est qu'un GÉNÉRATEUR, jamais un juge).

Recherche : BFS sur les états (ensemble de coefficients disponibles dans des
registres), chaque instruction ajoute un registre `vi+vj`, `vi-vj` ou
`vi<<a`. Budget de nœuds borné : au-delà, on abandonne honnêtement (les
étages rust/SMT restent disponibles) — aucune promesse de complétude.
"""

from ir import MASK, OP_COST, ir_eval, prog_cost, prog_on_tests

CHAIN_MAX_OPS = 4          # strictement moins cher que mul (coût 5)
CHAIN_NODE_BUDGET = 300_000


def _mul_const_of_spec(spec_prog, consts, n_inputs, width=64):
    """Si la spec est exactement `x * C` (un seul mul, l'autre opérande est un
    registre constant), retourne (reg_x, C), sinon None."""
    if width not in (8, 16, 32, 64) or len(spec_prog) != 1:
        return None
    op, r1, r2 = spec_prog[0][0], spec_prog[0][1], spec_prog[0][2]
    if op != "mul":
        return None
    n_base = n_inputs + len(consts)
    for rx, rc in ((r1, r2), (r2, r1)):
        if 0 <= rx < n_inputs and n_inputs <= rc < n_base:
            return rx, consts[rc - n_inputs]
    return None


def _shortest_chain(target, width, max_ops=CHAIN_MAX_OPS,
                    node_budget=CHAIN_NODE_BUDGET):
    """Plus courte séquence d'ops {+,-,<<a} transformant (1,) en un état
    contenant `target` (mod 2^width). Retourne la liste d'étapes
    ("add"|"sub"|"shl", i, j, a) ou None. i/j indexent les coefficients
    disponibles au moment de l'étape ; a est le montant de shift."""

    def emit(state, kind, i, j, a):
        if kind == "add":
            return (state[i] + state[j]) & MASK if width == 64 else \
                (state[i] + state[j]) & ((1 << width) - 1)
        if kind == "sub":
            return (state[i] - state[j]) & MASK if width == 64 else \
                (state[i] - state[j]) & ((1 << width) - 1)
        s = a & (width - 1)
        return (state[i] << s) & MASK if width == 64 else \
            (state[i] << s) & ((1 << width) - 1)

    start = (1,)
    if width != 64:
        start = (1 & ((1 << width) - 1),)
        if start[0] == 0:
            return None
    if target == start[0]:
        return None  # identité : pas de programme d'une instruction plus court
    if target == 0 or target == 1:
        return None
    # Banalité : 2^k se traite en un shl (k ≥ 1 ⇒ coût 1).
    best_states = {frozenset(start): (0, None, None)}
    frontier = [start]
    nodes = 0
    for depth in range(1, max_ops + 1):
        nxt = []
        for state in frontier:
            avail = list(state)
            n = len(avail)
            steps = []
            for i in range(n):
                for j in range(n):
                    if i != j:
                        steps.append(("sub", i, j, 0))
                        if i <= j:
                            steps.append(("add", i, j, 0))
            for i in range(n):
                for a in range(1, width):
                    steps.append(("shl", i, 0, a))
            for kind, i, j, a in steps:
                v = emit(state, kind, i, j, a)
                if v == target:
                    return _rebuild(state, kind, i, j, a, best_states)
                ns = state + (v,)
                key = frozenset(ns)
                if key in best_states:
                    continue
                nodes += 1
                if nodes > node_budget:
                    return None
                best_states[key] = (depth, state, (kind, i, j, a))
                nxt.append(ns)
        frontier = nxt
        if not frontier:
            return None
    return None


def _rebuild(state, kind, i, j, a, best_states):
    """Reconstruit les étapes depuis l'état de départ jusqu'à `state`, puis
    ajoute la dernière étape (kind, i, j, a)."""
    chain = []
    cur = state
    while True:
        depth, prev, step = best_states[frozenset(cur)]
        if prev is None:
            break
        chain.append(step)
        cur = prev
    chain.reverse()
    chain.append((kind, i, j, a))
    return chain


def synthesize(spec_prog, consts, n_inputs, width=64):
    """Retourne (prog, consts, cost) équivalent à `x * C` via chaîne
    add/sub/shl, ou None si aucun gain strict. Le programme émis est SSA
    (dest = n_base + i, opérandes < dest) et se termine par le registre
    contenant `x * C`."""
    hit = _mul_const_of_spec(spec_prog, consts, n_inputs, width)
    if hit is None:
        return None
    rx, target = hit
    chain = _shortest_chain(target, width)
    if chain is None or len(chain) >= OP_COST["mul"]:
        return None

    amounts = sorted({step[3] & (width - 1) for step in chain if step[0] == "shl"})
    cconsts = list(amounts)
    amt_reg = {a: n_inputs + k for k, a in enumerate(amounts)}
    n_base = n_inputs + len(cconsts)
    coef_reg = {0: rx}  # coefficient 1 → registre de x
    prog = []
    state = (1,)
    for k, (kind, i, j, a) in enumerate(chain):
        dest = n_base + k
        if kind == "shl":
            prog.append(("shl", coef_reg[i], amt_reg[a & (width - 1)], 0, 0))
            v = (state[i] << (a & (width - 1)))
        elif kind == "add":
            prog.append(("add", coef_reg[i], coef_reg[j], 0, 0))
            v = state[i] + state[j]
        else:
            prog.append(("sub", coef_reg[i], coef_reg[j], 0, 0))
            v = state[i] - state[j]
        m = MASK if width == 64 else (1 << width) - 1
        state = state + (v & m,)
        coef_reg[len(state) - 1] = dest
    return prog, cconsts, prog_cost(prog)


def check_equiv(spec_prog, spec_consts, cand_prog, cand_consts, n_inputs,
                tests, width=64):
    """Évaluation différentielle locale (génération seulement — le pipeline
    revalide par Bitwuzla + Lean 4)."""
    want = prog_on_tests(spec_prog, spec_consts, n_inputs, tests, width)
    got = prog_on_tests(cand_prog, cand_consts, n_inputs, tests, width)
    return all(a == b for a, b in zip(want, got))


if __name__ == "__main__":
    for c in (45, 73, 7, 105, 21, 315, 255):
        ch = _shortest_chain(c, 64)
        print(c, "->", len(ch) if ch else None, ch)
