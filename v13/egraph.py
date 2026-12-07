"""V15 — E-graph compact : Union-Find + hashconsing d'e-classes + base de
règles AUTO-APPRISES certifiées (style egglog).

Chaque e-classe est un ensemble d'e-nodes équivalents partageant un id
Union-Find ; le hashconsing déduplique les sous-expressions communes. La
saturation applique des règles sonores sur Z/2^w, l'extraction est une DP
bottom-up min-coût acyclique.

Règles apprises (chantier 5) :
  - `record_rule` n'est appelé QUE sur une preuve Lean OK (pipeline) ; la
    règle (LHS → RHS) est un théorème ∀x,y : sa généralisation aux variables
    d'entrée est sonore par instanciation (tout sous-arbre substitué à x
    évalue en un bitvec, l'identité reste vraie). Les constantes doivent
    correspondre EXACTEMENT ; largeur et version de sémantique indexées.
  - `apply_learned` résout les motifs similaires en < 1 ms (Étage 0 bis) ;
    le candidat reste RE-VÉRIFIÉ par toute la chaîne d'oracles (jamais cru).
  - Stockage : v13/.cache/learned_rules.json (env V15_RULES), écriture
    atomique, audit `lean_sha`, dédup, cap FIFO 512.

Références : egraphs-good/egg & egglog, Denali/OptiSat, Cranelift isle.
"""

import hashlib
import json
import os
import tempfile

from ir import (MASK, SHIFTS, SELECT, OPS, SIMD_OPS, COMMUTATIVE_ALL,
                mask_for, op_cost, ir_eval, shift_amt)

MAX_NODES = 6000
MAX_ROUNDS = 12
RULES_VERSION = "v15-rules-1"
IR_SEMANTICS_VERSION = "v15-ir-sem-2"
MAX_RULES = 512


def _fold(op, a, b, width=64):
    """Pliage constant exact (mêmes sémantiques que ir_eval)."""
    if op in SIMD_OPS:
        return ir_eval(op, a, b, 0, 128)
    if op in SHIFTS:
        return ir_eval(op, a, b & (width - 1), 0, width)
    return ir_eval(op, a, b, 0, width)


class EGraph:
    """E-graph : e-nodes hashconsés, e-classes Union-Find."""

    def __init__(self, width=64):
        self.width = width
        self.mask = mask_for(width)
        self.parent = []
        self.enodes = {}
        self.classes = {}
        self.n = 0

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
        self.classes[ra] = self.classes.get(ra, []) + self.classes.get(rb, [])
        del self.classes[rb]
        return ra

    def add(self, enode):
        if enode[0] in ("var", "const"):
            key = enode
        else:
            op = enode[0]
            kids = tuple(self.find(c) for c in enode[1:])
            if op in COMMUTATIVE_ALL and kids[1] < kids[0]:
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

    def from_ir(self, prog, consts, n_inputs, width=None):
        width = self.width if width is None else width
        regs = [self.add(("var", 0))]
        if n_inputs == 2:
            regs.append(self.add(("var", 1)))
        for c in consts:
            regs.append(self.add(("const", c & self.mask)))
        for inst in prog:
            op, r1, r2, r3 = inst[0], inst[1], inst[2], inst[3]
            a = regs[r1]
            if op in SHIFTS or op == "vshl32":
                amt = shift_amt(inst, consts, n_inputs, width)
                e = self.add((op, a, self.add(("const", amt))))
            elif op == "vpshufb":
                if not (n_inputs <= r2 < n_inputs + len(consts)):
                    raise ValueError("vpshufb exige un registre constant (masque)")
                e = self.add((op, a, self.add(("const", consts[r2 - n_inputs]
                                               & mask_for(128)))))
            elif op == SELECT:
                e = self.add((op, a, regs[r2], regs[r3]))
            else:
                e = self.add((op, a, regs[r2]))
            regs.append(e)
        return regs[-1]


def saturate(g, max_nodes=MAX_NODES, max_rounds=MAX_ROUNDS):
    """Saturation : règles sonores appliquées sur les e-classes."""
    commut = COMMUTATIVE_ALL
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
            for v in const_b:
                if op in ("add", "sub", "xor", "or") and v == 0:
                    g.union(c_root, a)
                if op == "and" and v == g.mask:
                    g.union(c_root, a)
                if op == "and" and v == 0:
                    g.union(c_root, g.add(("const", 0)))
                if op == "or" and v == g.mask:
                    g.union(c_root, g.add(("const", g.mask)))
                if op == "mul" and v == 1:
                    g.union(c_root, a)
                if op == "mul" and v == 0:
                    g.union(c_root, g.add(("const", 0)))
                if op == "mul" and v != 0 and (v & (v - 1)) == 0:
                    k = v.bit_length() - 1
                    g.union(c_root, g.add(("shl", a, g.add(("const", k)))))
                if op in SHIFTS and (v & (g.width - 1)) == 0:
                    g.union(c_root, a)
            for v in const_a:
                if op in ("add", "xor", "or") and v == 0:
                    g.union(c_root, b)
                if op == "mul" and v == 1:
                    g.union(c_root, b)
                if op == "mul" and v != 0 and (v & (v - 1)) == 0:
                    k = v.bit_length() - 1
                    g.union(c_root, g.add(("shl", b, g.add(("const", k)))))
            if a == b:
                if op in ("sub", "xor", "vxor128"):
                    g.union(c_root, g.add(("const", 0)))
                if op in ("and", "or"):
                    g.union(c_root, a)
                if op == "icmpeq":
                    g.union(c_root, g.add(("const", 1)))
                if op in ("icmpult", "icmpslt"):
                    g.union(c_root, g.add(("const", 0)))
                if op == "add":
                    g.union(c_root, g.add(("shl", a, g.add(("const", 1)))))
            for (op2, x, y) in [(e[0], e[1], e[2]) for e in ka if len(e) == 3
                                and e[0] in ("xor", "sub", "add", "and", "or")]:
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
            for (op2, x, y) in [(e[0], e[1], e[2]) for e in kb if len(e) == 3
                                and e[0] in ("xor", "add", "and", "or")]:
                if op == "xor" and op2 == "xor":
                    if y == a:
                        g.union(c_root, x)
                    if x == a:
                        g.union(c_root, y)
                if op == "sub" and op2 == "add" and x == a:
                    g.union(c_root, y)
                if op == "add" and op2 == "sub" and y == a:
                    g.union(c_root, x)
            if const_a and const_b and op not in SIMD_OPS:
                g.union(c_root, g.add(("const",
                                       _fold(op, const_a[0], const_b[0], g.width))))
            if op == "xor":
                MASKC = g.add(("const", g.mask))
                for and_side, other in ((b, a), (a, b)):
                    for e in list(g.classes.get(and_side, [])):
                        if e[0] == "and" and len(e) == 3 and other in (e[1], e[2]):
                            t = e[2] if e[1] == other else e[1]
                            neg = g.add(("xor", t, MASKC))
                            g.union(c_root, g.add(("and", other, neg)))
                ONE = g.add(("const", 1))
                ZERO = g.add(("const", 0))
                TWO = g.add(("const", 2))
                for base in (a, b):
                    base_consts = [e[1] for e in g.classes.get(base, [])
                                   if e[0] == "const"]
                    if g.mask not in base_consts:
                        continue
                    other = b if base == a else a
                    for e in list(g.classes.get(other, [])):
                        if e[0] == "sub" and len(e) == 3:
                            x, y = e[1], e[2]
                            y_consts = [k[1] for k in g.classes.get(y, [])
                                        if k[0] == "const"]
                            x_consts = [k[1] for k in g.classes.get(x, [])
                                        if k[0] == "const"]
                            if 1 in y_consts:
                                g.union(c_root, g.add(("sub", ZERO, x)))
                            if 1 in x_consts:
                                g.union(c_root, g.add(("sub", y, TWO)))
            if op == "or" and g.width == 64:
                for (e1, e2) in ((a, b), (b, a)):
                    for n1 in g.classes.get(e1, []):
                        if n1[0] not in ("shl", "lshr") or len(n1) != 3:
                            continue
                        c1 = [k[1] for k in g.classes.get(n1[2], [])
                              if k[0] == "const"]
                        if not c1:
                            continue
                        s1 = c1[0] & 63
                        want = "lshr" if n1[0] == "shl" else "shl"
                        for n2 in g.classes.get(e2, []):
                            if n2[0] != want or len(n2) != 3 or n2[1] != n1[1]:
                                continue
                            c2 = [k[1] for k in g.classes.get(n2[2], [])
                                  if k[0] == "const"]
                            if not c2:
                                continue
                            s2 = c2[0] & 63
                            if s1 != 0 and s2 == (64 - s1) & 63:
                                rot = "rotl" if n1[0] == "shl" else "rotr"
                                g.union(c_root, g.add((rot, n1[1],
                                                       g.add(("const", s1)))))
            if op == "rotl" and const_b:
                g.union(c_root, g.add(("rotr", a, g.add(
                    ("const", (g.width - (const_b[0] & (g.width - 1)))
                     & (g.width - 1))))))
            if op == "rotr" and const_b:
                g.union(c_root, g.add(("rotl", a, g.add(
                    ("const", (g.width - (const_b[0] & (g.width - 1)))
                     & (g.width - 1))))))
        old_enodes = dict(g.enodes)
        while True:
            normalized = {}
            extra_union = False
            for key, cid in g.enodes.items():
                if key[0] in ("var", "const"):
                    new_key = key
                else:
                    new_key = (key[0],) + tuple(g.find(k) for k in key[1:])
                    if key[0] in commut and new_key[2] < new_key[1]:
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
    """Extrait le plus petit représentant ACYCLIQUE connu de la classe
    (relaxation bottom-up, point fixe — jamais de récursion sur cycles)."""
    del cache
    roots = sorted({g.find(cid) for cid in g.classes})
    best = {}
    for cid in roots:
        for node in g.classes.get(cid, []):
            if node[0] in ("var", "const"):
                tree = node
                key = (0, _tree_size(tree), str(tree))
                old = best.get(cid)
                if old is None or key < old[0]:
                    best[cid] = (key, tree)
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
                cost = op_cost(node[0]) + sum(_tree_cost(c) for c in children)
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


def tree_to_prog(e, n_inputs, width=64):
    """Linéarise l'arbre extrait en IR (constantes collectées d'abord)."""
    mask = mask_for(width)
    consts = []

    def collect(x):
        if x[0] == "const":
            v = x[1] & mask
            if v not in consts:
                consts.append(v)
        elif x[0] != "var":
            for kid in x[1:]:
                collect(kid)

    collect(e)
    memo, prog = {}, []

    def const_reg(v):
        return n_inputs + consts.index(v & mask)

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
        elif x[0] in SHIFTS or x[0] == "vshl32":
            r1 = emit(x[1])
            lim = 31 if x[0] == "vshl32" else (width - 1)
            amt = x[2][1] & lim if x[2][0] == "const" else 0
            prog.append((x[0], r1, const_reg(amt), 0, amt))
        elif x[0] == "vpshufb":
            if x[2][0] != "const":
                raise ValueError("vpshufb exige un masque constant")
            r1 = emit(x[1])
            prog.append((x[0], r1, const_reg(x[2][1]), 0, 0))
        else:
            r1, r2 = emit(x[1]), emit(x[2])
            prog.append((x[0], r1, r2, 0, 0))
        r = n_inputs + len(consts) + len(prog) - 1
        memo[x] = r
        return r

    emit(e)
    if not prog:
        def const_reg_safe(v):
            v &= mask
            if v not in consts:
                consts.append(v)
            return n_inputs + consts.index(v)
        if e[0] == "var":
            prog.append(("add", e[1], const_reg_safe(0), 0, 0))
        else:
            prog.append(("xor", const_reg_safe(e[1]), const_reg_safe(0), 0, 0))
    return prog, consts


# ── Base de règles auto-apprises (egglog-like, certifiée Lean) ──

def rules_path():
    return os.environ.get("V15_RULES",
                          os.path.join(os.path.dirname(os.path.abspath(__file__)),
                                       ".cache", "learned_rules.json"))


_RULES_CACHE = {"path": None, "mtime": None, "rules": []}


def _tree_to_json(t):
    return [t[0]] + ([t[1]] if t[0] in ("var", "const")
                     else [_tree_to_json(k) for k in t[1:]])


def _json_to_tree(j):
    if j[0] in ("var", "const"):
        return (j[0], int(j[1]))
    return (j[0],) + tuple(_json_to_tree(k) for k in j[1:])


def load_rules():
    path = rules_path()
    try:
        mtime = os.path.getmtime(path)
    except OSError:
        _RULES_CACHE.update(path=path, mtime=None, rules=[])
        return []
    if (_RULES_CACHE["path"] == path and _RULES_CACHE["mtime"] == mtime):
        return _RULES_CACHE["rules"]
    rules = []
    try:
        with open(path, encoding="utf-8") as f:
            data = json.load(f)
        for r in data.get("rules", []):
            if (r.get("rules_version") != RULES_VERSION
                    or r.get("ir_semantics_version") != IR_SEMANTICS_VERSION):
                continue
            r = dict(r)
            r["lhs"] = _json_to_tree(r["lhs"])
            r["rhs"] = _json_to_tree(r["rhs"])
            rules.append(r)
    except (OSError, ValueError, KeyError, TypeError, IndexError):
        rules = []
    _RULES_CACHE.update(path=path, mtime=mtime, rules=rules)
    return rules


def _spec_tree(prog, consts, n_inputs, width):
    g = EGraph(width)
    root = g.from_ir(prog, consts, n_inputs)
    return extract(g, root)


def record_rule(name, spec_prog, spec_consts, cand_prog, cand_consts,
                n_inputs, lean_code, width=64):
    """Enregistre une règle GÉNÉRALISÉE — à appeler UNIQUEMENT après preuve
    Lean OK. Sonore par instanciation du théorème ∀x,y (les variables sont
    déjà universelles ; les constantes doivent matcher exactement)."""
    lhs = _spec_tree(spec_prog, spec_consts, n_inputs, width)
    rhs = _spec_tree(cand_prog, cand_consts, n_inputs, width)
    key = hashlib.sha256(json.dumps(
        [_tree_to_json(lhs), _tree_to_json(rhs), width, n_inputs],
        sort_keys=True).encode()).hexdigest()
    path = rules_path()
    data = {"rules_version": RULES_VERSION, "rules": []}
    try:
        with open(path, encoding="utf-8") as f:
            loaded = json.load(f)
        if loaded.get("rules_version") == RULES_VERSION:
            data = loaded
    except (OSError, ValueError):
        pass
    if any(r.get("key") == key for r in data["rules"]):
        return False
    data["rules"].append({
        "key": key, "name": name, "width": width, "n_inputs": n_inputs,
        "lhs": _tree_to_json(lhs), "rhs": _tree_to_json(rhs),
        "lean_sha": hashlib.sha256(lean_code.encode()).hexdigest(),
        "rules_version": RULES_VERSION,
        "ir_semantics_version": IR_SEMANTICS_VERSION,
        "proof_status": "LEAN_OK",
    })
    data["rules"] = data["rules"][-MAX_RULES:]
    os.makedirs(os.path.dirname(path) or ".", exist_ok=True)
    fd, tmp = tempfile.mkstemp(dir=os.path.dirname(path) or ".")
    try:
        with os.fdopen(fd, "w", encoding="utf-8") as f:
            json.dump(data, f, indent=1, sort_keys=True)
        os.replace(tmp, path)
    except OSError:
        try:
            os.remove(tmp)
        except OSError:
            pass
    _RULES_CACHE.update(path=None, mtime=None, rules=[])
    return True


def match_tree(pat, tree, binds):
    """Match structurel : ('var',i) lie n'importe quel sous-arbre (cohérent),
    ('const',c) exige l'égalité exacte, opérateurs commutatifs essayés dans
    les deux ordres. Retourne le dict de liaisons ou None."""
    if pat[0] == "var":
        i = pat[1]
        if i in binds:
            return binds if binds[i] == tree else None
        out = dict(binds)
        out[i] = tree
        return out
    if pat[0] == "const":
        return binds if tree == pat else None
    if tree[0] != pat[0] or len(tree) != len(pat):
        return None
    orders = [(1, 2)] if len(pat) != 3 or pat[0] not in COMMUTATIVE_ALL \
        else [(1, 2), (2, 1)]
    if len(pat) == 4:
        orders = [(1, 2, 3)]
    for order in orders:
        cur = binds
        for pi, ti in zip(order, range(1, len(pat))):
            cur = match_tree(pat[pi], tree[ti], cur)
            if cur is None:
                break
        if cur is not None:
            return cur
    return None


def instantiate(pat, binds):
    if pat[0] == "var":
        return binds[pat[1]]
    if pat[0] == "const":
        return pat
    return (pat[0],) + tuple(instantiate(k, binds) for k in pat[1:])


def apply_learned(prog, consts, n_inputs, width=64):
    """Étage 0 bis (< 1 ms) : applique la meilleure règle apprise compatible.
    Retourne (prog2, consts2, cost2) strictement moins cher, ou None. Le
    candidat est ENSUITE re-vérifié par la chaîne complète — jamais cru."""
    try:
        rules = load_rules()
        if not rules:
            return None
        tree = _spec_tree(prog, consts, n_inputs, width)
        cur_cost = sum(op_cost(p[0]) for p in prog)
        best = None
        for r in rules:
            # n_inputs n'est PAS exigé : la règle est un théorème ∀variables,
            # sound par liaison de sous-arbres quelle que soit l'arité cible.
            if r.get("width") != width:
                continue
            binds = match_tree(r["lhs"], tree, {})
            if binds is None:
                continue
            try:
                rhs = instantiate(r["rhs"], binds)
                cost = _tree_cost(rhs)
                if cost >= cur_cost:
                    continue
                p2, c2 = tree_to_prog(rhs, n_inputs, width)
                cost2 = sum(op_cost(p[0]) for p in p2)
                if cost2 < cur_cost and (best is None or cost2 < best[2]):
                    best = (p2, c2, cost2)
            except (ValueError, KeyError, IndexError):
                continue
        return best
    except Exception:
        return None


def optimize_ir(prog, consts, n_inputs, max_rounds=MAX_ROUNDS, width=64):
    """Étage 0 : règles apprises (instantané) + e-graph (saturation).
    Retourne (prog2, consts2, cost2) si STRICTEMENT moins cher, sinon None.
    Aucun candidat non-vérifié n'est cru : le pipeline revalide TOUT."""
    cur_cost = sum(op_cost(p[0]) for p in prog)
    best = apply_learned(prog, consts, n_inputs, width)
    try:
        g = EGraph(width)
        root = g.from_ir(prog, consts, n_inputs)
        saturate(g, max_rounds=max_rounds)
        tree = extract(g, root)
        new_cost = _tree_cost(tree)
        if new_cost < cur_cost:
            prog2, consts2 = tree_to_prog(tree, n_inputs, width)
            cost2 = sum(op_cost(p[0]) for p in prog2)
            if cost2 < cur_cost and (best is None or cost2 < best[2]):
                best = (prog2, consts2, cost2)
    except (ValueError, RuntimeError):
        pass
    return best
