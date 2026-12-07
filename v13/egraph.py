"""V13 — E-graph compact : Union-Find + hashconsing d'e-classes (chantier 5).

Remplace l'ensemble plat d'arbres dépliés de V12 (`seen = {canon(root)}`) par
une vraie structure egg : chaque e-classe est un ensemble d'e-nodes
équivalents partageant un identifiant Union-Find ; le hashconsing déduplique
les sous-expressions communes. La saturation applique des règles sonores sur
Z/2^64, l'extraction est une programmation dynamique bottom-up min-coût.

Références :
- egraphs-good/egg & egglog : Union-Find, e-classes, extraction par DP.
- Denali / OptiSat : réécritures algébriques + extraction min-coût.
- bytecodealliance/wasmtime (Cranelift isle) : réductions de force.
"""

from ir import MASK, SHIFTS, SELECT, OPS, OP_COST, op_cost, ir_eval, shift_amt

MAX_NODES = 6000
MAX_ROUNDS = 12


def _fold(op, a, b):
    """Pliage constant exact sur Z/2^64 (mêmes sémantiques que ir_eval)."""
    if op in SHIFTS:
        return ir_eval(op, a, b & 63, 0)
    return ir_eval(op, a, b, 0)


class EGraph:
    """E-graph : e-nodes hashconsés, e-classes Union-Find."""

    def __init__(self):
        self.parent = []            # Union-Find : parent[i]
        self.enodes = {}            # enode canonique -> class id
        self.classes = {}           # class id -> [enodes]
        self.n = 0

    # ── Union-Find ──
    def find(self, c):
        p = self.parent
        while p[c] != c:
            p[c] = p[p[c]]
            c = p[c]
        return c

    def union(self, a, b):
        ra, rb = self.find(a), self.find(b)
        if ra == rb:
            return ra
        if rb < ra:
            ra, rb = rb, ra
        self.parent[rb] = ra
        # fusion des listes d'e-nodes
        self.classes[ra] = self.classes.get(ra, []) + self.classes.get(rb, [])
        del self.classes[rb]
        return ra

    # ── Hashconsing ──
    def add(self, enode):
        """enode = ("var", i) | ("const", c) | (op, cid1, cid2[, cid3]).
        Retourne l'id de l'e-classe."""
        if enode[0] in ("var", "const"):
            key = enode
        else:
            op = enode[0]
            kids = tuple(self.find(c) for c in enode[1:])
            if op in ("xor", "and", "or", "add", "mul") and kids[1] < kids[0]:
                kids = (kids[1], kids[0])
            key = (op,) + kids
        if key in self.enodes:
            return self.enodes[key]
        cid = self.n
        self.parent.append(cid)
        self.enodes[key] = cid
        self.classes[cid] = [key]
        self.n += 1
        return cid

    def canon_enode(self, enode):
        if enode[0] in ("var", "const"):
            return enode
        return (enode[0],) + tuple(self.find(c) for c in enode[1:])

    # ── Construction depuis l'IR ──
    def from_ir(self, prog, consts, n_inputs):
        """Construit le DAG d'e-classes d'un programme IR (partage par
        hashconsing : les sous-expressions communes ne comptent qu'une fois)."""
        regs = [self.add(("var", 0))]
        if n_inputs == 2:
            regs.append(self.add(("var", 1)))
        for c in consts:
            regs.append(self.add(("const", c & MASK)))
        for inst in prog:
            op, r1, r2, r3 = inst[0], inst[1], inst[2], inst[3]
            a = regs[r1]
            if op in SHIFTS:
                amt = shift_amt(inst, consts, n_inputs)
                e = self.add((op, a, self.add(("const", amt))))
            elif op == SELECT:
                e = self.add((op, a, regs[r2], regs[r3]))
            else:
                e = self.add((op, a, regs[r2]))
            regs.append(e)
        return regs[-1]


def _class_has(c, enodes_by_class, pred):
    return any(pred(e) for e in enodes_by_class.get(c, []))


def saturate(g, max_nodes=MAX_NODES, max_rounds=MAX_ROUNDS):
    """Saturation : règles sonores appliquées sur les e-classes."""
    commut = ("xor", "and", "or", "add", "mul")
    for _ in range(max_rounds):
        added = False
        snapshot = list(g.enodes.keys())
        for key in snapshot:
            if g.n >= max_nodes:
                return
            if key[0] in ("var", "const"):
                continue
            op = key[0]
            kids = key[1:]
            if op in commut:
                g.add((op, kids[1], kids[0]) + kids[2:])
            c_root = g.enodes[key]
            # ── règles locales (enfants résolus via leurs e-classes) ──
            if op == "select" and len(kids) == 3:
                if kids[1] == kids[2]:
                    g.union(c_root, kids[1])
                continue
            if len(kids) != 2:
                continue
            a, b = kids
            ka = g.classes.get(a, [])
            kb = g.classes.get(b, [])
            const_a = [e[1] for e in ka if e[0] == "const"]
            const_b = [e[1] for e in kb if e[0] == "const"]
            # identités avec constante
            for v in const_b:
                if op in ("add", "sub", "xor", "or") and v == 0:
                    g.union(c_root, a)
                if op == "and" and v == MASK:
                    g.union(c_root, a)
                if op == "and" and v == 0:
                    g.union(c_root, g.add(("const", 0)))
                if op == "or" and v == MASK:
                    g.union(c_root, g.add(("const", MASK)))
                if op == "mul" and v == 1:
                    g.union(c_root, a)
                if op == "mul" and v == 0:
                    g.union(c_root, g.add(("const", 0)))
                if op == "mul" and v != 0 and (v & (v - 1)) == 0:
                    k = v.bit_length() - 1
                    g.union(c_root, g.add(("shl", a, g.add(("const", k)))))
                if op in SHIFTS and (v & 63) == 0:
                    g.union(c_root, a)
            for v in const_a:
                if op in ("add", "xor", "or") and v == 0:
                    g.union(c_root, b)
                if op == "mul" and v == 1:
                    g.union(c_root, b)
                if op == "mul" and v != 0 and (v & (v - 1)) == 0:
                    k = v.bit_length() - 1
                    g.union(c_root, g.add(("shl", b, g.add(("const", k)))))
            # x ∘ x
            if a == b:
                if op in ("sub", "xor"):
                    g.union(c_root, g.add(("const", 0)))
                if op in ("and", "or"):
                    g.union(c_root, a)
                if op == "icmpeq":
                    g.union(c_root, g.add(("const", 1)))
                if op in ("icmpult", "icmpslt"):
                    g.union(c_root, g.add(("const", 0)))
                if op == "add":
                    g.union(c_root, g.add(("shl", a, g.add(("const", 1)))))
            # (a^b)^b → a, (a&b)&b → a&b (hashcons), (a+b)-b → a, (a-b)+b → a
            for (op2, x, y) in [(e[0], e[1], e[2]) for e in ka if len(e) == 3 and e[0] in
                                ("xor", "sub", "add", "and", "or")]:
                if op == "xor" and op2 == "xor":
                    if y == a:
                        g.union(c_root, x)
                    if x == a:
                        g.union(c_root, y)
                if op == "sub" and op2 == "add":
                    if y == b:
                        g.union(c_root, x)
                    if x == b:
                        g.union(c_root, y)
                if op == "add" and op2 == "sub" and y == b:
                    g.union(c_root, x)
            for (op2, x, y) in [(e[0], e[1], e[2]) for e in kb if len(e) == 3 and e[0] in
                                ("xor", "add", "and", "or")]:
                if op == "xor" and op2 == "xor":
                    if y == a:
                        g.union(c_root, x)
                    if x == a:
                        g.union(c_root, y)
                if op == "sub" and op2 == "add" and x == a:
                    g.union(c_root, y)
                if op == "add" and op2 == "sub" and y == a:
                    g.union(c_root, x)
            # pliage constant
            if const_a and const_b:
                g.union(c_root, g.add(("const", _fold(op, const_a[0], const_b[0]))))
            # absorption : xor(A, and(A, C)) → and(A, ~C)   (et symétrique)
            if op == "xor":
                MASKC = g.add(("const", MASK))
                for and_side, other in ((b, a), (a, b)):
                    for e in list(g.classes.get(and_side, [])):
                        if e[0] == "and" and len(e) == 3 and other in (e[1], e[2]):
                            t = e[2] if e[1] == other else e[1]
                            neg = g.add(("xor", t, MASKC))
                            g.union(c_root, g.add(("and", other, neg)))
                # ~(x - 1) → 0 - x   (xor avec MASK d'un sub par 1)
                # V13.2 : la règle symétrique ~(1 - y) → 0 - y était FAUSSE
                # (en Z/2^64 : ~(1-y) = y-2, pas -y — contre-exemple y=3 :
                #  ~(1-3) = 1 ≠ 2^64-3). La forme correcte à DEUX constantes :
                ONE = g.add(("const", 1))
                ZERO = g.add(("const", 0))
                TWO = g.add(("const", 2))
                for base in (a, b):
                    base_consts = [e[1] for e in g.classes.get(base, []) if e[0] == "const"]
                    if MASK not in base_consts:
                        continue
                    other = b if base == a else a
                    for e in list(g.classes.get(other, [])):
                        if e[0] == "sub" and len(e) == 3:
                            x, y = e[1], e[2]
                            y_consts = [k[1] for k in g.classes.get(y, []) if k[0] == "const"]
                            x_consts = [k[1] for k in g.classes.get(x, []) if k[0] == "const"]
                            if 1 in y_consts:
                                g.union(c_root, g.add(("sub", ZERO, x)))
                            if 1 in x_consts:
                                g.union(c_root, g.add(("sub", y, TWO)))
            # or(shl(x,c1), lshr(x,64−c1)) → rotl(x,c1) — fusion de rotation
            # (Cranelift/instcombine ; sémantique Z/2^64, s1 ∈ [1..63])
            if op == "or":
                for (e1, e2) in ((a, b), (b, a)):
                    for n1 in g.classes.get(e1, []):
                        if n1[0] not in ("shl", "lshr") or len(n1) != 3:
                            continue
                        c1 = [k[1] for k in g.classes.get(n1[2], []) if k[0] == "const"]
                        if not c1:
                            continue
                        s1 = c1[0] & 63
                        want = "lshr" if n1[0] == "shl" else "shl"
                        for n2 in g.classes.get(e2, []):
                            if n2[0] != want or len(n2) != 3 or n2[1] != n1[1]:
                                continue
                            c2 = [k[1] for k in g.classes.get(n2[2], []) if k[0] == "const"]
                            if not c2:
                                continue
                            s2 = c2[0] & 63
                            if s1 != 0 and s2 == (64 - s1) & 63:
                                rot = "rotl" if n1[0] == "shl" else "rotr"
                                g.union(c_root, g.add((rot, n1[1], g.add(("const", s1)))))
            # rotl/rotr : même classe à quantités complémentaires
            if op == "rotl" and const_b:
                g.union(c_root, g.add(("rotr", a, g.add(("const", (64 - (const_b[0] & 63)) & 63)))))
            if op == "rotr" and const_b:
                g.union(c_root, g.add(("rotl", a, g.add(("const", (64 - (const_b[0] & 63)) & 63)))))
        # unions du tour → rehash complet des e-nodes canoniques +
        # reconstruction des classes (V13.2 : plus de listes obsolètes
        # mélangeant d'anciens ids d'enfants).
        old_enodes = dict(g.enodes)
        while True:
            normalized = {}
            extra_union = False
            for key, cid in g.enodes.items():
                if key[0] in ("var", "const"):
                    new_key = key
                else:
                    new_key = (key[0],) + tuple(g.find(k) for k in key[1:])
                    if key[0] in ("xor", "and", "or", "add", "mul") and new_key[2] < new_key[1]:
                        new_key = (new_key[0], new_key[2], new_key[1]) + new_key[3:]
                root_id = g.find(cid)
                if new_key in normalized:
                    root_id = g.union(normalized[new_key], root_id)
                    extra_union = True
                normalized[new_key] = g.find(root_id)
            g.enodes = {key: g.find(cid) for key, cid in normalized.items()}
            if not extra_union:
                break
        rebuilt_classes = {}
        for key, cid in g.enodes.items():
            rebuilt_classes.setdefault(g.find(cid), []).append(key)
        g.classes = rebuilt_classes
        if extra_union or g.enodes != old_enodes:
            added = True
        if not added:
            break


def extract(g, root, cache=None):
    """Extrait le plus petit représentant ACYCLIQUE connu de la classe.

    V13.2 : relaxation bottom-up sur les représentants finis (l'ancienne
    version récursive bouclait sans fin sur les classes cycliques créées
    par x&x → x, x|x → x, select(c,x,x) → x). Une e-node n'est candidate
    que si tous ses enfants possèdent déjà un représentant fini : les
    cycles seuls ne créent donc jamais d'expression extractible.
    """
    del cache  # compatibilité de signature : la relaxation n'en a pas besoin
    roots = sorted({g.find(cid) for cid in g.classes})
    best = {}  # eclass -> (tie_key, tree)

    # Les feuilles fournissent les premiers représentants de coût zéro.
    for cid in roots:
        for node in g.classes.get(cid, []):
            if node[0] in ("var", "const"):
                tree = node
                key = (0, _tree_size(tree), str(tree))
                old = best.get(cid)
                if old is None or key < old[0]:
                    best[cid] = (key, tree)

    # Coûts d'opérateurs strictement positifs → |roots|+1 passes suffisent
    # à propager les représentants finis minimaux ; arrêt au point fixe.
    for _ in range(len(roots) + 1):
        previous = dict(best)
        updated = dict(best)
        changed = False
        for cid in roots:
            for node in g.classes.get(cid, []):
                if node[0] in ("var", "const"):
                    continue
                child_ids = [g.find(kid) for kid in node[1:]]
                if not all(child in previous for child in child_ids):
                    continue
                children = [previous[child][1] for child in child_ids]
                tree = (node[0],) + tuple(children)
                cost = op_cost(node[0]) + sum(_tree_cost(child) for child in children)
                key = (cost, _tree_size(tree), str(tree))
                old = updated.get(cid)
                if old is None or key < old[0]:
                    updated[cid] = (key, tree)
                    changed = True
        best = updated
        if not changed:
            break

    root = g.find(root)
    if root not in best:
        raise RuntimeError("aucun représentant acyclique extractible pour cette e-class")
    return best[root][1]


def _tree_cost(t):
    if t[0] in ("var", "const"):
        return 0
    return op_cost(t[0]) + sum(_tree_cost(x) for x in t[1:])


def _tree_size(t):
    if t[0] in ("var", "const"):
        return 1
    return 1 + sum(_tree_size(x) for x in t[1:])


def tree_to_prog(e, n_inputs):
    """Linéarise l'arbre extrait en IR (constantes collectées d'abord)."""
    consts = []

    def collect(x):
        if x[0] == "const":
            v = x[1] & MASK
            if v not in consts:
                consts.append(v)
        elif x[0] != "var":
            for kid in x[1:]:
                collect(kid)

    collect(e)
    memo, prog = {}, []

    def const_reg(v):
        return n_inputs + consts.index(v & MASK)

    def emit(x):
        if x[0] == "var":
            return x[1]
        if x[0] == "const":
            return const_reg(x[1])
        if x in memo:
            return memo[x]
        if x[0] == SELECT:
            rc, rt, rf = emit(x[1]), emit(x[2]), emit(x[3])
            prog.append((SELECT, rc, rt, rf, 0))
        elif x[0] in SHIFTS:
            r1 = emit(x[1])
            amt = x[2][1] & 63 if x[2][0] == "const" else 0
            prog.append((x[0], r1, const_reg(amt), 0, amt))
        else:
            r1, r2 = emit(x[1]), emit(x[2])
            prog.append((x[0], r1, r2, 0, 0))
        r = n_inputs + len(consts) + len(prog) - 1
        memo[x] = r
        return r

    emit(e)
    if not prog:
        # Racine var/constante : l'IR ne peut pas exprimer « sortie = registre
        # de base » avec zéro instruction — on émet une identité de coût 1
        # (bug V13.2 : un prog vide faisait évaluer le DERNIER registre de
        # base, ex. y au lieu de x pour (x^y)^y).
        def const_reg_safe(v):
            v &= MASK
            if v not in consts:
                consts.append(v)
            return n_inputs + consts.index(v)
        if e[0] == "var":
            prog.append(("add", e[1], const_reg_safe(0), 0, 0))
        else:
            prog.append(("xor", const_reg_safe(e[1]), const_reg_safe(0), 0, 0))
    return prog, consts


def optimize_ir(prog, consts, n_inputs, max_rounds=MAX_ROUNDS):
    """Étage 0 : retourne (prog2, consts2, cost2) si STRICTEMENT moins cher,
    sinon None. Aucun candidat non-vérifié n'est cru : le pipeline revalide."""
    g = EGraph()
    root = g.from_ir(prog, consts, n_inputs)
    saturate(g, max_rounds=max_rounds)
    best = extract(g, root)
    cur_cost = sum(op_cost(p[0]) for p in prog)
    new_cost = _tree_cost(best)
    if new_cost >= cur_cost:
        return None
    prog2, consts2 = tree_to_prog(best, n_inputs)
    cost2 = sum(op_cost(p[0]) for p in prog2)
    if cost2 >= cur_cost:
        return None
    return (prog2, consts2, cost2)
