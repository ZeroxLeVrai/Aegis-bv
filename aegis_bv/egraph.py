"""Aegis-bv — E-graph + règles auto-apprises certifiées (style egglog).

PARTIE B intégrée :
  B1 SEMANTIC E-GRAPH : empreinte bit-extensionnelle sur 32 vecteurs de base
     par e-classe. Deux classes de même empreinte sont des CANDIDATES de fusion :
     elles ne sont unionnées QU'APRÈS validation par symbolic_equiv_ir (Bitwuzla).
     Jamais d'union sur la seule empreinte (une collision n'est pas une preuve).
  B2 ABSTRACTION DE CONSTANTES (EPSO-like) : schémas paramétriques déduits de
     relations structurelles prouvées — c1 == 1<<c2 (mul puissance de 2 → shl)
     et c1 + c2 == width (shifts complémentaires → rotl). Une seule preuve
     débloque toute la famille ; le candidat reste RE-VÉRIFIÉ par les oracles.
  B5 LARGEURS PROUVÉES : chaque règle porte `widths` (liste des largeurs
     réellement prouvées) ou "any" UNIQUEMENT si la preuve paramétrique Lean a
     réussi. `bv_decide` est mono-largeur : aucune universalité sans preuve.
  + V18 : identités Hacker's Delight SONORES. L'identité « floor ↔
     (x|y)-((x^y)>>1) » du cahier des charges est FAUSSE (c'est le ceil ;
     x=1,y=2 → 1≠2) : elle n'est PAS ajoutée. Forme floor alternative utilisée :
     (x>>1)+(y>>1)+(x&y&1), égale à (x&y)+((x^y)>>1) sur Z/2^w.
"""

import atexit
import json
import heapq
import os
import subprocess
import threading

from ops_ext import EXT_OPS

from ir import (MASK, SHIFTS, CAST_OPS, SELECT, OPS, SIMD_OPS,
                COMMUTATIVE_ALL,
                mask_for, op_cost, ir_eval, shift_amt, base_tests, prog_on_tests)

MAX_NODES = 6000
MAX_ROUNDS = 12
RULES_VERSION = "v18-rules-2"
IR_SEMANTICS_VERSION = "v16-conv-sem-1"
MAX_RULES = 512
SEMANTIC_POINTS = 32
SEMANTIC_MAX_PAIRS = 24
SEMANTIC_MAX_NODES = 400
_AC_OPS = frozenset(op for op in COMMUTATIVE_ALL if op != "mulhu")

# ── Kernel extraction Rust (0.6.1 — roadmap P1) ─────────────────────────────
#
# Branch-and-bound DAG-aware porté en Rust : en Python, la copie des frozenset
# et la récursion pèsent lourd sur les expressions composées ; en Rust, un
# bitset rend chaque branchement quasi instantané. Le Rust PROPOSE l'extraction
# (paires cid, node_idx) ; Python reconstruit l'arbre et Lean dispose — ce
# kernel n'est PAS dans la TCB. Activation : AEGIS_RUST_EXTRACT=1, seuil
# len(g.classes) >= 12. Fail-soft : toute erreur → extract_dag_exact Python.

_EXTRACT_RS = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                           "egraph_extract.rs")
_EXTRACT_BUILD_DIR = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                                  ".build")
_EXTRACT_BIN = os.path.join(_EXTRACT_BUILD_DIR, "aegis_extract")
_EXTRACT_STAMP = os.path.join(_EXTRACT_BUILD_DIR, "extract.stamp")
# Flags rapides sous qemu-user (AEGIS_EMULATED=1) : rustc émulé + LTO est
# extrêmement lent. Voir ll_ast._EMULATED pour le rationale.
_EXTRACT_FLAGS = (["-C", "opt-level=0"]
                  if os.environ.get("AEGIS_EMULATED") else
                  ["-C", "opt-level=3", "-C", "lto=fat", "-C", "codegen-units=1",
                   "-C", "panic=abort", "-C", "strip=symbols"])
_EXTRACT_LOCK = threading.Lock()
_EXTRACT_SERVER_OPT_IN = os.environ.get("AEGIS_RUST_SERVER", "1").lower() not in (
    "0", "false", "off", "no", "")
_EXTRACT_WORKER = None
_EXTRACT_WORKER_LOCK = threading.Lock()
_EXTRACT_MAX_FRAME = 64 * 1024 * 1024
# 0.6.1 : kernel Rust ON par défaut (fallback fail-soft vers Python).
# Désactiver avec AEGIS_RUST_EXTRACT=0.
_EXTRACT_OPT_IN = os.environ.get("AEGIS_RUST_EXTRACT", "1").lower() not in (
    "0", "false", "off", "no", "")
# Seuil mesuré (0.6.1) : le kernel Rust e2e paie un subprocess fixe ~5 ms
# (fork/exec + protocole texte). Le Python extract_dag_exact coûte ~0.003 ms
# par classe sur les graphes linéaires mais explose (branch-and-bound,
# récursion profonde) sur les gros e-graphs saturés. En dessous de 256
# classes, le Python est plus rapide e2e ; au-dessus, on tente Rust
# (fail-soft si le kernel échoue ou budget épuisé).
_EXTRACT_MIN_CLASSES = 256


def _fold(op, a, b, width=64):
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
        self.n_inputs = 1
        self._ac_index = {}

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

    def _ac_signature(self, enode, stack=frozenset()):
        op = enode[0]
        if op not in _AC_OPS or len(enode) != 3:
            return None
        flat = []
        for kid in enode[1:]:
            kid = self.find(kid)
            if kid in stack:
                return None
            candidates = self.classes.get(kid, ())
            if len(candidates) == 1:
                child = candidates[0]
                if child[0] == op and len(child) == 3:
                    nested = self._ac_signature(child, stack | {kid})
                    if nested is None:
                        return None
                    flat.extend(nested[1])
                    continue
            flat.append(kid)
        return (op, tuple(sorted(flat)))

    def _rebuild_ac_index(self):
        index = {}
        for key, cid in self.enodes.items():
            signature = self._ac_signature(key, frozenset({self.find(cid)}))
            if signature is not None:
                index.setdefault(signature, self.find(cid))
        self._ac_index = index

    def _merge_ac_classes(self):
        index = {}
        merged = False
        for key, cid in list(self.enodes.items()):
            root = self.find(cid)
            signature = self._ac_signature(key, frozenset({root}))
            if signature is None:
                continue
            previous = index.get(signature)
            if previous is None:
                index[signature] = root
                continue
            previous = self.find(previous)
            if previous != root:
                self.union(previous, root)
                merged = True
                root = self.find(previous)
            index[signature] = root
        return merged

    def add(self, enode):
        if enode[0] in ("var", "const"):
            key = enode
        else:
            op = enode[0]
            kids = tuple(self.find(c) for c in enode[1:])
            if op in COMMUTATIVE_ALL and len(kids) >= 2 and kids[1] < kids[0]:
                kids = (kids[1], kids[0]) + kids[2:]
            key = (op,) + kids
        if key in self.enodes:
            return self.enodes[key]
        signature = self._ac_signature(key)
        if signature is not None and signature in self._ac_index:
            root = self.find(self._ac_index[signature])
            self._ac_index[signature] = root
            self.enodes[key] = root
            self.classes.setdefault(root, []).append(key)
            return root
        cid = self.n
        self.parent.append(cid)
        self.enodes[key] = cid
        self.classes[cid] = [key]
        self.n += 1
        if signature is not None:
            self._ac_index.setdefault(signature, cid)
        return cid

    def canon_enode(self, enode):
        if enode[0] in ("var", "const"):
            return enode
        return (enode[0],) + tuple(self.find(c) for c in enode[1:])

    def from_ir(self, prog, consts, n_inputs, width=None):
        width = self.width if width is None else width
        self.n_inputs = n_inputs
        # 0.4.1 : arité quelconque (1..6) — un e-node `var i` par entrée.
        regs = [self.add(("var", i)) for i in range(n_inputs)]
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
            elif op in EXT_OPS:
                raise ValueError(f"{op} : non modélisé par l'e-graph (étage ignoré)")
            elif op in CAST_OPS:
                # 0.4.9 — conversions natives : k via le registre constant
                # r2 (miroir des shifts) ; e-node (op, x, const k).
                k = shift_amt(inst, consts, n_inputs, width)
                e = self.add((op, a, self.add(("const", k))))
            elif op in ("vextract32", "vinsert32", "vperm32",
                        "vsaddsat32", "vssubsat32"):
                raise ValueError(
                    f"{op} : non modélisé par l'e-graph (étage ignoré)")
            elif op == SELECT:
                e = self.add((op, a, regs[r2], regs[r3]))
            else:
                e = self.add((op, a, regs[r2]))
            regs.append(e)
        return regs[-1]


def _has(g, cid, op, k1=None, k2=None):
    for e in g.classes.get(g.find(cid), []):
        if e[0] != op or len(e) < 2:
            continue
        if k1 is not None and g.find(e[1]) != g.find(k1):
            continue
        if k2 is not None and (len(e) < 3 or g.find(e[2]) != g.find(k2)):
            continue
        return True
    return False


def _hyperion_identities(g):
    """Identités Hacker's Delight SONORES (unions seulement si motif reconnu)."""
    if g.width != 64:
        return
    ZERO = g.add(("const", 0)); ONE = g.add(("const", 1))
    MASKC = g.add(("const", g.mask))
    for key in list(g.enodes.keys()):
        if key[0] in ("var", "const"):
            continue
        op = key[0]; kids = key[1:]
        root = g.enodes[key]
        if len(kids) != 2:
            continue
        a, b = kids
        # isolate-lsb : x ^ (x & (x-1)) → x & (0-x)
        if op == "xor":
            for (inner, other) in ((b, a), (a, b)):
                if _has(g, inner, "and", other) and any(
                        _has(g, t, "sub", other, ONE)
                        for e in g.classes.get(g.find(inner), []) if e[0] == "and"
                        for t in [e[2] if g.find(e[1]) == g.find(other) else e[1]]):
                    g.union(root, g.add(("and", other, g.add(("sub", ZERO, other)))))
        # différence bit-à-bit : x - (x & y) → x & ~y
        if op == "sub" and _has(g, b, "and", a):
            for e in g.classes.get(g.find(b), []):
                if e[0] == "and" and g.find(e[1]) == g.find(a):
                    g.union(root, g.add(("and", a, g.add(("xor", e[2], MASKC)))))
        # factorisation de masque : (x&c)|(y&c) → (x|y)&c
        if op == "or":
            for ea in g.classes.get(g.find(a), []):
                if ea[0] != "and":
                    continue
                for eb in g.classes.get(g.find(b), []):
                    if eb[0] != "and":
                        continue
                    for (x, c1) in ((ea[1], ea[2]), (ea[2], ea[1])):
                        for (y, c2) in ((eb[1], eb[2]), (eb[2], eb[1])):
                            if g.find(c1) == g.find(c2):
                                g.union(root, g.add(("and", g.add(("or", x, y)), c1)))
        # moyenne-floor (forme alternative sonore)
        if op == "add":
            for (p, q) in ((a, b), (b, a)):
                if not _has(g, q, "lshr"):
                    continue
                for eq in g.classes.get(g.find(q), []):
                    if eq[0] != "lshr":
                        continue
                    if 1 not in [k[1] for k in g.classes.get(g.find(eq[2]), [])
                                 if k[0] == "const"]:
                        continue
                    if not _has(g, eq[1], "xor"):
                        continue
                    for ex in g.classes.get(g.find(eq[1]), []):
                        if ex[0] != "xor":
                            continue
                        x, y = ex[1], ex[2]
                        if _has(g, p, "and", x, y):
                            hx = g.add(("lshr", x, ONE)); hy = g.add(("lshr", y, ONE))
                            lsb = g.add(("and", g.add(("and", x, y)), ONE))
                            g.union(root, g.add(("add", g.add(("add", hx, hy)), lsb)))
            # 0.6.0 (retours Colab) — x + (0 - y) → x - y : normalise la
            # négation explicite pour que les formes `+ (0 - t)` et `- t`
            # partagent la même e-classe (lookup lean-db, règles apprises).
            for (p, q) in ((a, b), (b, a)):
                for eq in g.classes.get(g.find(q), []):
                    if eq[0] != "sub":
                        continue
                    if 0 not in [k[1] for k in g.classes.get(g.find(eq[1]), [])
                                 if k[0] == "const"]:
                        continue
                    g.union(root, g.add(("sub", p, eq[2])))
            # 0.6.0 — (x | (x-1)) + 1 → x + (x & -x) : smear du bit bas +
            # retenue (HD §2) ; vérifiée exhaustivement en 8 bits et par
            # échantillonnage en 64 bits avant intégration.
            for (p, q) in ((a, b), (b, a)):
                if 1 not in [k[1] for k in g.classes.get(g.find(q), [])
                             if k[0] == "const"]:
                    continue
                for ep in g.classes.get(g.find(p), []):
                    if ep[0] != "or":
                        continue
                    for (u, v) in ((ep[1], ep[2]), (ep[2], ep[1])):
                        if any(e[0] == "sub" and g.find(e[1]) == g.find(u)
                               and 1 in [k[1] for k in g.classes.get(e[2], [])
                                         if k[0] == "const"]
                               for e in g.classes.get(g.find(v), [])):
                            g.union(root, g.add(("add", u, g.add(
                                ("and", u, g.add(("sub", ZERO, u)))))))
        # 0.6.0 (retours Colab) — identités and/xor sonores (HD §2) :
        #   x & ~y → x ^ (x & y) ;  (x ^ y) & x → x & ~y ;
        #   ~x & (x-1) → (x & -x) - 1 (masque sous le bit bas).
        if op == "and":
            for (p, q) in ((a, b), (b, a)):
                for eq in g.classes.get(g.find(q), []):
                    if eq[0] != "xor" or len(eq) != 3:
                        continue
                    if g.find(eq[2]) == g.find(MASKC):
                        t = eq[1]
                    elif g.find(eq[1]) == g.find(MASKC):
                        t = eq[2]
                    else:
                        t = None
                    if t is not None:
                        g.union(root, g.add(("xor", p, g.add(("and", p, t)))))
                    for (u, v) in ((eq[1], eq[2]), (eq[2], eq[1])):
                        if g.find(u) == g.find(p):
                            g.union(root, g.add(("and", p,
                                                 g.add(("xor", v, MASKC)))))
                for es in g.classes.get(g.find(p), []):
                    if es[0] != "sub" or len(es) != 3:
                        continue
                    if 1 not in [k[1] for k in g.classes.get(g.find(es[2]), [])
                                 if k[0] == "const"]:
                        continue
                    for eq in g.classes.get(g.find(q), []):
                        if eq[0] != "xor" or len(eq) != 3:
                            continue
                        if (g.find(eq[1]) == g.find(es[1])
                                and g.find(eq[2]) == g.find(MASKC)) or \
                           (g.find(eq[2]) == g.find(es[1])
                                and g.find(eq[1]) == g.find(MASKC)):
                            x = es[1]
                            g.union(root, g.add(("sub", g.add(
                                ("and", x, g.add(("sub", ZERO, x)))), ONE)))


def _cast_absorption(g):
    """0.4.9 — absorption des conversions de largeur (unions sonores).

    Les zext/trunc partagent la valeur `x & (2^k - 1)` (troncature
    représentée zéro-étendue dans l'IR plat) :
    - composition   : f(g(x, k2), k1) ≡ f(x, min(k1, k2)) pour f, g ∈
      {zext, trunc}, et zext(sext(x, k2), k1) ≡ zext(x, min(k1, k2)) ;
    - masque        : and(zext(x, k), C) ≡ and(x, C & (2^k - 1)) pour C
      constante (le masque traverse la conversion).
    sext(sext(x, k2), k1) ≡ sext(x, min(k1, k2)). Toute autre combinaison
    (sext au-dessus d'une troncature plus large) n'est PAS unie.
    """
    if g.width <= 1:
        return
    for key in list(g.enodes.keys()):
        if key[0] not in CAST_OPS or len(key) != 3:
            continue
        op, x, k1_node = key
        root = g.enodes[key]
        k1s = [e[1] for e in g.classes.get(k1_node, []) if e[0] == "const"]
        if not k1s:
            continue
        k1 = k1s[0]
        inner = [e for e in g.classes.get(x, [])
                 if e[0] in CAST_OPS and len(e) == 3]
        for e in inner:
            k2s = [c[1] for c in g.classes.get(e[2], []) if c[0] == "const"]
            if not k2s:
                continue
            k2 = k2s[0]
            if op in ("zext", "trunc"):
                g.union(root, g.add((op, e[1],
                                     g.add(("const", min(k1, k2))))))
            elif e[0] in ("sext", "zext"):
                g.union(root, g.add(("sext", e[1],
                                     g.add(("const", min(k1, k2))))))
        for ea in g.classes.get(x, []):
            if ea[0] != "and" or len(ea) != 3:
                continue
            for (m, other) in ((ea[1], ea[2]), (ea[2], ea[1])):
                cs = [c[1] for c in g.classes.get(m, []) if c[0] == "const"]
                if cs and op in ("zext", "trunc"):
                    g.union(g.add(("and", other, g.add(
                        ("const", cs[0] & ((1 << k1) - 1))))), root)
    for key in list(g.enodes.keys()):
        if key[0] != "and" or len(key) != 3:
            continue
        for (c_node, a) in ((key[1], key[2]), (key[2], key[1])):
            cs = [e[1] for e in g.classes.get(c_node, [])
                  if e[0] == "const"]
            if not cs:
                continue
            for e in g.classes.get(a, []):
                if e[0] not in ("zext", "trunc") or len(e) != 3:
                    continue
                ks = [c[1] for c in g.classes.get(e[2], [])
                      if c[0] == "const"]
                if ks:
                    g.union(g.add(key), g.add(("and", e[1], g.add(
                        ("const", cs[0] & ((1 << ks[0]) - 1))))))


def _db_folds(g):
    """0.5.0 — plis KnownBits/DemandedBits SONORES (unions sur motifs
    prouvés, aucun juge ici) :
    - fusion de masques : and(and(x,M1),M2) ≡ and(x, M1&M2) et
      or(or(x,M1),M2) ≡ or(x, M1|M2) — seuls les bits demandés au sommet
      comptent, les deux masques se composent algébriquement ;
    - identités de bits connus : and(x, tout-uns) ≡ x, and(x, 0) ≡ 0,
      or/xor/add(x, 0) ≡ x, mul(x, 1) ≡ x ;
    - extension inutile avant troncature : trunc(zext(x,k), j) ≡
      trunc(x, j) et trunc(sext(x,k), j) ≡ trunc(x, j) pour j ≤ k (les
      bits bas traversent l'extension — le DemandedBits de la troncature
      ne demande que j bits).
    Le candidat extrait reste intégralement re-vérifié par les oracles."""
    if g.width <= 1:
        return
    ZERO = g.add(("const", 0))
    ONE = g.add(("const", 1))
    MASKC = g.add(("const", g.mask))
    for key in list(g.enodes.keys()):
        if len(key) != 3:
            continue
        op, a, b = key
        if op not in ("and", "or", "xor", "add", "mul"):
            continue
        root = g.enodes[key]
        for (c_node, other) in ((b, a), (a, b)):
            cs = [e[1] for e in g.classes.get(c_node, []) if e[0] == "const"]
            if not cs:
                continue
            cv = cs[0]
            if op == "and" and cv == g.mask:
                g.union(root, other)
            elif op == "and" and cv == 0:
                g.union(root, ZERO)
            elif op in ("or", "xor", "add") and cv == 0:
                g.union(root, other)
            elif op == "mul" and cv == 1:
                g.union(root, other)
        if op not in ("and", "or"):
            continue
        for (inner, m_node) in ((a, b), (b, a)):
            for e in g.classes.get(inner, []):
                if e[0] != op or len(e) != 3:
                    continue
                for (x, m1) in ((e[1], e[2]), (e[2], e[1])):
                    c1 = [k[1] for k in g.classes.get(m1, [])
                          if k[0] == "const"]
                    c2 = [k[1] for k in g.classes.get(m_node, [])
                          if k[0] == "const"]
                    if c1 and c2:
                        merged = (c1[0] | c2[0]) if op == "or" \
                            else (c1[0] & c2[0])
                        g.union(root, g.add((op, x,
                                             g.add(("const", merged)))))
    for key in list(g.enodes.keys()):
        if key[0] != "trunc" or len(key) != 3:
            continue
        root = g.enodes[key]
        js = [e[1] for e in g.classes.get(key[2], []) if e[0] == "const"]
        if not js:
            continue
        j = js[0]
        for e in g.classes.get(key[1], []):
            if e[0] not in ("zext", "sext") or len(e) != 3:
                continue
            ks = [c[1] for c in g.classes.get(e[2], []) if c[0] == "const"]
            if ks and j <= ks[0]:
                g.union(root, g.add(("trunc", e[1], g.add(("const", j)))))


def _semantic_merge(g, max_pairs=SEMANTIC_MAX_PAIRS):
    """B1 : fusion sémantique par bit-extensionalité + VALIDATION Bitwuzla.

    Une empreinte identique ne suffit JAMAIS à unionner : chaque paire
    candidate est soumise à symbolic_equiv_ir ; seules les paires PROUVÉES
    sont fusionnées. Sans Bitwuzla, aucune fusion (aucun risque).
    """
    if g.n > SEMANTIC_MAX_NODES or g.width not in (8, 16, 32, 64):
        return 0
    try:
        from smt_synth import symbolic_equiv_ir
    except Exception:
        return 0
    tests = base_tests(g.n_inputs, g.width)[:SEMANTIC_POINTS]
    if not tests:
        return 0
    # Perf : extraire TOUTES les classes avec UNE carte de coûts DAG et des
    # mémos d'arbres partagés — extract(g, cid) par classe re-dérivait la
    # carte complète à chaque appel (O(classes²) par passe de saturation).
    dag = _dag_cost_map(g)
    ex_cache = {}
    memos = {"tc": {}, "ts": {}}
    sigs = {}
    trees = {}
    for cid in sorted({g.find(c) for c in g.classes}):
        try:
            t = extract(g, cid, cache=ex_cache, dag_memo=dag, cost_memos=memos)
        except RuntimeError:
            continue
        try:
            p, cs = tree_to_prog(t, g.n_inputs, g.width)
            vals = tuple(prog_on_tests(p, cs, g.n_inputs, tests, g.width))
        except (ValueError, KeyError, IndexError, RuntimeError):
            continue
        trees[cid] = (p, cs)
        sigs.setdefault(vals, []).append(cid)
    merged = 0
    for group in sigs.values():
        if len(group) < 2:
            continue
        base_cid = group[0]
        for cid in group[1:]:
            if merged >= max_pairs:
                return merged
            if g.find(base_cid) == g.find(cid):
                continue
            pa, ca = trees[base_cid]
            pb, cb = trees[cid]
            try:
                ok, _cex = symbolic_equiv_ir(pb, pa, cb, g.n_inputs,
                                             timeout_s=10, spec_consts=ca,
                                             width=g.width)
            except Exception:
                ok = False
            if ok:
                g.union(base_cid, cid)
                merged += 1
    return merged




def _union_const_mul_chain(g, root, c, base):
    """V24 — const_mul récursif : unionne un e-node `mul(base, c)` (c > 1 non
    puissance de 2) avec le sous-arbre add/sub/shl reconstruit depuis la
    chaîne const_mul (cache const_mul_cache.json inclus), appliqué à `base`.

    SONORE par construction : la chaîne est une identité d'anneau Z/2^w
    (chaque étape reconstruit le coefficient exact) Appliquée au multiplicative
    `base` — le coefficient 1 est mappé sur l'e-node de `base`, JAMAIS sur une
    constante. Refus silencieux (fail-soft) si la chaîne est absente, trop
    longue (>= mul), ou incohérente. Largeurs supportées par const_mul
    uniquement (8/16/32/64).
    """
    if g.width not in (8, 16, 32, 64):
        return
    c &= g.mask
    if c <= 1 or (c & (c - 1)) == 0:
        return
    try:
        from const_mul import (_chain_for, OP_COST, cache_lookup,
                               cache_store)
        # V25.1 : cache V23 réellement consulté (la docstring le promettait
        # déjà) — plus aucun subprocess Rust redondant sur constantes déjà
        # vues ; `warmup` pré-remplit le mémo en parallèle.
        chain = cache_lookup(g.width, c)
        if chain is None:
            chain = _chain_for(c, g.width)
            if chain:
                cache_store(g.width, c, chain)
    except Exception:
        return
    if not chain or len(chain) >= OP_COST["mul"]:
        return
    m = g.mask
    coef = {1 & m: base}  # coefficient 1 == le multiplicande (e-node), pas const 1
    cur = coef[1 & m]
    for (kind, vi, vj, a) in chain:
        try:
            if kind == "shl":
                amt = a & (g.width - 1)
                base = coef[vi]
                cur = g.add(("shl", base, g.add(("const", amt))))
                val = (vi << amt) & m
            elif kind == "add":
                cur = g.add(("add", coef[vi], coef[vj]))
                val = (vi + vj) & m
            elif kind == "sub":
                cur = g.add(("sub", coef[vi], coef[vj]))
                val = (vi - vj) & m
            else:
                return
        except KeyError:
            return
        coef[val] = cur
    if coef.get(c) is None or g.find(coef[c]) != g.find(cur):
        return
    g.union(root, coef[c])


def saturate(g, max_nodes=MAX_NODES, max_rounds=MAX_ROUNDS, semantic=True):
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
            op = key[0]; kids = key[1:]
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
            ka = g.classes.get(a, []); kb = g.classes.get(b, [])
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
                    g.union(c_root, g.add(("shl", a,
                                           g.add(("const", v.bit_length() - 1)))))
                if op == "mul" and v > 1 and (v & (v - 1)) != 0:
                    _union_const_mul_chain(g, c_root, v, a)  # V24 récursif
                if op in SHIFTS and (v & (g.width - 1)) == 0:
                    g.union(c_root, a)
            for v in const_a:
                if op in ("add", "xor", "or") and v == 0:
                    g.union(c_root, b)
                if op == "mul" and v == 1:
                    g.union(c_root, b)
                if op == "mul" and v != 0 and (v & (v - 1)) == 0:
                    g.union(c_root, g.add(("shl", b,
                                           g.add(("const", v.bit_length() - 1)))))
                if op == "mul" and v > 1 and (v & (v - 1)) != 0:
                    _union_const_mul_chain(g, c_root, v, b)  # V24 récursif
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
                    if y == a: g.union(c_root, x)
                    if x == a: g.union(c_root, y)
                if op == "sub" and op2 == "add":
                    if y == b: g.union(c_root, x)
                    if x == b: g.union(c_root, y)
                if op == "add" and op2 == "sub" and y == b:
                    g.union(c_root, x)
            for (op2, x, y) in [(e[0], e[1], e[2]) for e in kb if len(e) == 3
                                and e[0] in ("xor", "add", "and", "or")]:
                if op == "xor" and op2 == "xor":
                    if y == a: g.union(c_root, x)
                    if x == a: g.union(c_root, y)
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
                            g.union(c_root, g.add(("and", other,
                                                   g.add(("xor", t, MASKC)))))
                ONE = g.add(("const", 1)); ZERO = g.add(("const", 0))
                TWO = g.add(("const", 2))
                for base in (a, b):
                    if g.mask not in [e[1] for e in g.classes.get(base, [])
                                      if e[0] == "const"]:
                        continue
                    other = b if base == a else a
                    for e in list(g.classes.get(other, [])):
                        if e[0] == "sub" and len(e) == 3:
                            x, y = e[1], e[2]
                            if 1 in [k[1] for k in g.classes.get(y, []) if k[0] == "const"]:
                                g.union(c_root, g.add(("sub", ZERO, x)))
                            if 1 in [k[1] for k in g.classes.get(x, []) if k[0] == "const"]:
                                g.union(c_root, g.add(("sub", y, TWO)))
            if op == "or" and g.width == 64:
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
                            if c2 and s1 != 0 and (c2[0] & 63) == (64 - s1) & 63:
                                rot = "rotl" if n1[0] == "shl" else "rotr"
                                g.union(c_root, g.add((rot, n1[1],
                                                       g.add(("const", s1)))))
            if op == "rotl" and const_b:
                g.union(c_root, g.add(("rotr", a, g.add(("const",
                    (g.width - (const_b[0] & (g.width - 1))) & (g.width - 1))))))
            if op == "rotr" and const_b:
                g.union(c_root, g.add(("rotl", a, g.add(("const",
                    (g.width - (const_b[0] & (g.width - 1))) & (g.width - 1))))))
        _hyperion_identities(g)
        _cast_absorption(g)
        _db_folds(g)
        if semantic:
            if _semantic_merge(g):
                added = True
        old_enodes = dict(g.enodes)
        while True:
            normalized = {}; extra_union = False
            for key, cid in g.enodes.items():
                if key[0] in ("var", "const"):
                    new_key = key
                else:
                    new_key = (key[0],) + tuple(g.find(k) for k in key[1:])
                    if key[0] in commut and len(new_key) >= 3 and new_key[2] < new_key[1]:
                        new_key = (new_key[0], new_key[2], new_key[1]) + new_key[3:]
                root_id = g.find(cid)
                if new_key in normalized:
                    root_id = g.union(normalized[new_key], root_id)
                    extra_union = True
                normalized[new_key] = g.find(root_id)
            g.enodes = {key: g.find(cid) for key, cid in normalized.items()}
            rebuilt = {}
            for key, cid in g.enodes.items():
                rebuilt.setdefault(g.find(cid), []).append(key)
            g.classes = rebuilt
            if g._merge_ac_classes():
                added = True
                continue
            g._rebuild_ac_index()
            break
        if os.environ.get("AEGIS_KB") == "1":
            from kb_analysis import fold_known
            if fold_known(g):
                added = True
        if extra_union or g.enodes != old_enodes:
            added = True
        if not added:
            break


def _dag_cost_map(g):
    """Coût DAG par e-classe : chaque classe ENFANT UNIQUE est comptée une
    seule fois par nœud (partage), et chaque classe est mémoïsée une fois
    globalement. Garde anti-cycle : une classe déjà sur la pile d'évaluation
    vaut +inf (le nœud concerné est écarté du choix). Heuristique de
    sélection — jamais une promesse de minimalité."""
    memo = {}
    stack = set()

    def dag_cost(cid):
        if cid in memo:
            return memo[cid]
        if cid in stack:
            return float("inf")
        stack.add(cid)
        try:
            best = float("inf")
            for node in g.classes.get(cid, []):
                if node[0] in ("var", "const"):
                    best = min(best, 0)
                    continue
                subs = {}
                for k in node[1:]:
                    c = g.find(k)
                    if c not in subs:
                        subs[c] = dag_cost(c)
                if any(s == float("inf") for s in subs.values()):
                    continue
                best = min(best, op_cost(node[0]) + sum(subs.values()))
            memo[cid] = best
            return best
        finally:
            stack.discard(cid)

    for cid in list(g.classes):
        dag_cost(cid)
    return memo


def extract(g, root, cache=None, dag_memo=None, cost_memos=None):
    """Extrait le plus petit représentant ACYCLIQUE connu de la classe.

    V19.1 : la sélection minimise (coût DAG, coût arbre, taille) — le coût DAG
    ne compte chaque sous-expression égale qu'une fois, ce qui favorise les
    formes à partage effectif (le partage final est bien réalisé par
    tree_to_prog, qui mémoïse les sous-expressions égales par valeur). Le
    représentant reste un ARBRE acyclique garanti par le point fixe ; le coût
    DAG n'est qu'une heuristique de choix, jamais une promesse de minimalité.
    `cache` (dict) mémoïse les coûts entre appels sur un même graphe ; son
    invalidation reste à la charge de l'appelant si le graphe change.
    `dag_memo` (dict) : carte de coûts DAG précalculée (ex. une fois pour
    TOUTES les classes dans _semantic_merge — la re-dériver par appel rendait
    la passe O(classes²)). `cost_memos` (dict tc/ts) : mémoïsation des coûts
    d'arbre partagée entre appels sur le même graphe (même contrat
    d'invalidation que `cache`).
    """
    roots = sorted({g.find(cid) for cid in g.classes})
    memo = cache if isinstance(cache, dict) else {}
    if isinstance(cost_memos, dict) and isinstance(cost_memos.get("tc"), dict):
        tc_memo = cost_memos["tc"]
    else:
        tc_memo = {}
    if isinstance(cost_memos, dict) and isinstance(cost_memos.get("ts"), dict):
        ts_memo = cost_memos["ts"]
    else:
        ts_memo = {}

    def tree_cost(t):
        # Mémo clé par VALEUR (les arbres sont hachables) : une clé id() serait
        # fausse dès qu'un tuple libéré est recyclé par le GC avec le même id.
        stack = [t]
        while stack:
            cur = stack[-1]
            if cur[0] in ("var", "const"):
                tc_memo[cur] = 0
                stack.pop(); continue
            if cur in tc_memo:
                stack.pop(); continue
            pending = [c for c in cur[1:] if c not in tc_memo]
            if pending:
                stack.extend(pending); continue
            tc_memo[cur] = (op_cost(cur[0])
                            + sum(tc_memo[c] for c in cur[1:]))
            stack.pop()
        return tc_memo[t]

    def tree_size(t):
        stack = [t]
        while stack:
            cur = stack[-1]
            if cur[0] in ("var", "const"):
                ts_memo[cur] = 1
                stack.pop(); continue
            if cur in ts_memo:
                stack.pop(); continue
            pending = [c for c in cur[1:] if c not in ts_memo]
            if pending:
                stack.extend(pending); continue
            ts_memo[cur] = 1 + sum(ts_memo[c] for c in cur[1:])
            stack.pop()
        return ts_memo[t]

    # Coût DAG par e-classe : chaque classe UNIQUE est comptée une fois
    # (partage effectif — un nœud add(x,x) ne paie le coût de x qu'une fois),
    # garde anti-cycle (une classe déjà sur la pile vaut +inf et est écartée).
    if not isinstance(dag_memo, dict):
        dag_memo = _dag_cost_map(g)

    def dag_cost(cid):
        return dag_memo.get(cid, float("inf"))

    best = {}
    for cid in roots:
        if cid in memo:
            best[cid] = memo[cid]
            continue
        for node in g.classes.get(cid, []):
            if node[0] in ("var", "const"):
                key = (0, 0, 0, str(node))
                if cid not in best or key < best[cid][0]:
                    best[cid] = (key, node)
    for _ in range(len(roots) + 1):
        previous = dict(best); updated = dict(best); changed = False
        for cid in roots:
            for node in g.classes.get(cid, []):
                if node[0] in ("var", "const"):
                    continue
                child_ids = [g.find(k) for k in node[1:]]
                if not all(c in previous for c in child_ids):
                    continue
                children = [previous[c][1] for c in child_ids]
                tree = (node[0],) + tuple(children)
                # Perf : str(tree) (sérialisation complète, O(taille)) n'est
                # nécessaire QUE pour départager une égalité exacte de
                # (coût DAG, coût arbre, taille) — le calculer pour chaque
                # candidat de chaque classe à chaque round dominait la passe.
                k3 = (dag_cost(cid), tree_cost(tree), tree_size(tree))
                cur = updated.get(cid)
                if cur is None or k3 < cur[0][:3]:
                    updated[cid] = (k3 + (str(tree),), tree)
                    changed = True
                elif k3 == cur[0][:3]:
                    s = str(tree)
                    if s < cur[0][3]:
                        updated[cid] = (k3 + (s,), tree)
                        changed = True
        best = updated
        if not changed:
            break
    for cid, val in best.items():
        memo[cid] = val
    root = g.find(root)
    if root not in best:
        raise RuntimeError("aucun représentant acyclique extractible")
    return best[root][1]


# ── Kernel extraction Rust (0.6.1 — roadmap P1) ─────────────────────────────

def _extract_fingerprint():
    import hashlib
    h = hashlib.sha256()
    with open(_EXTRACT_RS, "rb") as f:
        h.update(f.read())
    h.update(b"\x00")
    h.update("\x00".join(_EXTRACT_FLAGS).encode())
    return h.hexdigest()[:16]


def _compile_extract():
    """Compile egraph_extract.rs si nécessaire. None si rustc absent,
    compilation échouée, ou sous qemu-user (AEGIS_EMULATED) sans cache
    RISC-V précompilé : rustc émulé est trop lent — repli sur
    extract_dag_exact Python (fail-soft)."""
    if (os.environ.get("AEGIS_EMULATED")
            and not os.environ.get("AEGIS_RISCV_PREBUILT")):
        return None
    with _EXTRACT_LOCK:
        try:
            os.makedirs(_EXTRACT_BUILD_DIR, exist_ok=True)
            fp = _extract_fingerprint()
            if os.path.exists(_EXTRACT_BIN) and os.path.exists(_EXTRACT_STAMP):
                with open(_EXTRACT_STAMP, "r", encoding="utf-8") as stamp:
                    if stamp.read() == fp:
                        return _EXTRACT_BIN
            subprocess.run(["rustc"] + _EXTRACT_FLAGS
                           + ["-o", _EXTRACT_BIN, _EXTRACT_RS],
                           check=True, capture_output=True, timeout=120)
            with open(_EXTRACT_STAMP, "w") as f:
                f.write(fp)
            return _EXTRACT_BIN
        except Exception:
            return None


def _read_exact(stream, size):
    chunks = []
    while size:
        chunk = stream.read(size)
        if not chunk:
            raise IOError("flux Rust incomplet")
        chunks.append(chunk)
        size -= len(chunk)
    return b"".join(chunks)


def _close_extract_worker():
    global _EXTRACT_WORKER
    worker = _EXTRACT_WORKER
    _EXTRACT_WORKER = None
    if worker is None:
        return
    proc = worker[1]
    try:
        if proc.stdin is not None:
            proc.stdin.close()
    except Exception:
        pass
    try:
        proc.wait(timeout=1)
    except Exception:
        try:
            proc.kill()
            proc.wait(timeout=1)
        except Exception:
            pass
    try:
        if proc.stdout is not None:
            proc.stdout.close()
    except Exception:
        pass


def _stop_extract_worker():
    with _EXTRACT_WORKER_LOCK:
        _close_extract_worker()


def _worker_request(binary, uarch, payload):
    global _EXTRACT_WORKER
    key = (binary, bool(uarch))
    with _EXTRACT_WORKER_LOCK:
        try:
            if _EXTRACT_WORKER is not None and _EXTRACT_WORKER[0] != key:
                _close_extract_worker()
            if _EXTRACT_WORKER is None:
                command = [binary, "--server"]
                if uarch:
                    command.append("--uarch-extract")
                proc = subprocess.Popen(
                    command, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                    stderr=subprocess.DEVNULL, bufsize=0)
                _EXTRACT_WORKER = (key, proc)
            proc = _EXTRACT_WORKER[1]
            frame = len(payload).to_bytes(8, "little") + payload
            proc.stdin.write(frame)
            proc.stdin.flush()
            header = _read_exact(proc.stdout, 8)
            size = int.from_bytes(header, "little")
            if size > _EXTRACT_MAX_FRAME:
                raise IOError("réponse Rust trop grande")
            return _read_exact(proc.stdout, size)
        except Exception:
            _close_extract_worker()
            return None


atexit.register(_stop_extract_worker)


def _uarch_node_cost(node, costs):
    if node in costs:
        return costs[node]
    return costs[node[0]]


_UARCH_SCALE = 1000


def _protocol_cost(value):
    return max(0, int(round(float(value) * _UARCH_SCALE)))


def _reachable_nodes(g, root):
    root = g.find(root)
    seen = set()
    stack = [root]
    nodes = []
    while stack:
        cid = g.find(stack.pop())
        if cid in seen:
            continue
        seen.add(cid)
        for node in g.classes.get(cid, ()):
            if node[0] in ("var", "const"):
                continue
            nodes.append(node)
            stack.extend(g.find(kid) for kid in node[1:])
    return nodes


def _uarch_ports(g, root, arch=None):
    try:
        import uarch_twin
    except Exception:
        return {}
    arch = arch or os.environ.get("AEGIS_UARCH_ARCH") \
        or uarch_twin.DEFAULT_ARCH
    out = {}
    for node in _reachable_nodes(g, root):
        try:
            usage = uarch_twin.op_uarch_port_usage(
                node[0], arch=arch, width=g.width)
        except Exception:
            usage = {}
        if usage:
            out[node] = {str(port): _protocol_cost(weight)
                         for port, weight in usage.items()}
    return out


def _uarch_scaled_costs(g, root, costs, ports):
    """Coûts entiers partagés par le repli Python et le kernel Rust."""
    nodes = _reachable_nodes(g, root)
    pressure = {}
    for node in nodes:
        for port in ports.get(node, {}):
            pressure[port] = pressure.get(port, 0) + 1
    scaled = {}
    for key, value in costs.items():
        if not isinstance(key, tuple):
            scaled[key] = _protocol_cost(value)
    for node in nodes:
        penalty = 0
        for port, weight in ports.get(node, {}).items():
            penalty += weight * max(0, pressure.get(port, 0) - 1)
        scaled[node] = _protocol_cost(_uarch_node_cost(node, costs)) + penalty
    return scaled


def _uarch_costs(g, arch=None):
    """Poids uarch par opcode, avec remise contextuelle shl+add fusionné."""
    try:
        import uarch_twin
    except Exception:
        return None
    arch = arch or os.environ.get("AEGIS_UARCH_ARCH") \
        or uarch_twin.DEFAULT_ARCH
    costs = {}
    for nodes in g.classes.values():
        for node in nodes:
            op = node[0]
            if op in ("var", "const") or op in costs:
                continue
            try:
                cost = uarch_twin.op_uarch_cost(op, arch=arch, width=g.width)
            except Exception:
                return None
            if cost is None or cost <= 0:
                return None
            costs[op] = cost
    uses = {}
    for nodes in g.classes.values():
        for node in nodes:
            for kid in node[1:]:
                root = g.find(kid)
                uses[root] = uses.get(root, 0) + 1
    try:
        lea_cost = uarch_twin.op_uarch_latency("lea", arch=arch)
    except Exception:
        lea_cost = None
    if lea_cost is not None and lea_cost > 0 and g.width in (32, 64):
        for nodes in g.classes.values():
            for node in nodes:
                if node[0] != "add" or len(node) != 3:
                    continue
                left, right = node[1:]
                if g.find(left) == g.find(right):
                    continue
                for shift_side in (left, right):
                    shift_root = g.find(shift_side)
                    shift_nodes = g.classes.get(shift_root, ())
                    if len(shift_nodes) != 1 or uses.get(shift_root, 0) != 1:
                        continue
                    shift = shift_nodes[0]
                    if shift[0] != "shl" or len(shift) != 3:
                        continue
                    const_nodes = g.classes.get(g.find(shift[2]), ())
                    if len(const_nodes) != 1 or const_nodes[0][0] != "const":
                        continue
                    amount = const_nodes[0][1] & (g.width - 1)
                    if amount not in (1, 2, 3):
                        continue
                    shift_cost = costs.get("shl")
                    if shift_cost is not None:
                        costs[node] = max(0, lea_cost - shift_cost)
    return costs


def _serialize_egraph(g, root, max_states, uarch_costs=None, uarch_ports=None):
    """Sérialise l'e-graph et, en mode uarch, les coûts et ports mis à l'échelle."""
    root = g.find(root)
    rel = set()
    stack = [root]
    while stack:
        cid = stack.pop()
        if cid in rel:
            continue
        rel.add(g.find(cid))
        for node in g.classes.get(g.find(cid), ()):
            if node[0] not in ("var", "const"):
                stack.extend(g.find(k) for k in node[1:])
    rel_list = sorted(rel)
    cid_map = {c: i for i, c in enumerate(rel_list)}
    lines = [f"{len(rel_list)} {cid_map[root]} {max_states}"]
    enodes = []
    for cid in rel_list:
        rcid = cid_map[cid]
        for idx, node in enumerate(g.classes.get(cid, ())):
            if node[0] in ("var", "const"):
                if uarch_costs is None:
                    enodes.append(f"{rcid} {idx} 0 0")
                else:
                    enodes.append(f"{rcid} {idx} 0 0 0 0")
                continue
            kids = [cid_map[g.find(k)] for k in node[1:]]
            if uarch_costs is None:
                enodes.append(
                    f"{rcid} {idx} {op_cost(node[0])} {len(kids)} "
                    + " ".join(str(k) for k in kids))
                continue
            try:
                uarch_cost = _uarch_node_cost(node, uarch_costs)
            except KeyError:
                raise ValueError("coût uarch manquant")
            port_map = (uarch_ports or {}).get(node, {})
            port_tokens = [f"{port}:{weight}"
                           for port, weight in sorted(port_map.items())]
            fields = [str(rcid), str(idx), str(op_cost(node[0])),
                      str(_protocol_cost(uarch_cost)), str(len(port_tokens))]
            fields.extend(port_tokens)
            fields.append(str(len(kids)))
            fields.extend(str(kid) for kid in kids)
            enodes.append(" ".join(fields))
    lines.append(str(len(enodes)))
    lines.extend(enodes)
    return "\n".join(lines) + "\n", cid_map, rel_list


def _run_extract_rust(g, root, max_states, uarch=False, arch=None):
    """Exécute le kernel Rust, avec poids uarch optionnels et repli fail-soft."""
    binary = _compile_extract()
    if binary is None:
        return None
    try:
        costs = _uarch_costs(g, arch) if uarch else None
        if uarch and costs is None:
            return None
        ports = _uarch_ports(g, root, arch) if uarch and costs is not None else None
        payload, cid_map, rel_list = _serialize_egraph(
            g, root, max_states, uarch_costs=costs, uarch_ports=ports)
        command = [binary] + (["--uarch-extract"] if uarch else [])
        output = None
        if _EXTRACT_SERVER_OPT_IN:
            output = _worker_request(binary, uarch, payload.encode("utf-8"))
        if output is None:
            r = subprocess.run(command, input=payload.encode("utf-8"),
                               capture_output=True, timeout=60)
            if r.returncode != 0:
                return None
            output = r.stdout
    except Exception:
        return None
    try:
        out_lines = output.decode("utf-8").strip().split("\n")
        if not out_lines:
            return None
        header = out_lines[0].split()
        if header[0] == "BUDGET_EXHAUSTED":
            return None
        if header[0] != "OK" or len(header) != 3:
            return None
        n_chosen = int(header[2])
        if len(out_lines) - 1 != n_chosen:
            return None
        # Reconstruire l'arbre Python depuis les paires (cid_rust, node_idx)
        chosen = {}  # cid_rust → node Python
        for line in out_lines[1:]:
            parts = line.split()
            if len(parts) != 2:
                return None
            rcid, node_idx = int(parts[0]), int(parts[1])
            if rcid >= len(rel_list):
                return None
            cid_py = rel_list[rcid]
            nodes = g.classes.get(cid_py, ())
            if node_idx >= len(nodes):
                return None
            chosen[rcid] = nodes[node_idx]
        # Reconstruction récursive de l'arbre
        trees = {}

        def tree_of(rcid):
            if rcid in trees:
                return trees[rcid]
            node = chosen.get(rcid)
            if node is None:
                return None
            if node[0] in ("var", "const"):
                trees[rcid] = node
                return node
            kids = []
            for k in node[1:]:
                krcid = cid_map[g.find(k)]
                tk = tree_of(krcid)
                if tk is None:
                    return None
                kids.append(tk)
            t = (node[0],) + tuple(kids)
            trees[rcid] = t
            return t

        root_rcid = cid_map[g.find(root)]
        return tree_of(root_rcid)
    except Exception:
        return None


def extract_dag_exact(g, root, max_states=4096, uarch=False, arch=None):
    """Extraction DAG-aware bornée, avec pondération uarch optionnelle.

    `uarch=True` utilise les latences approximatives de `uarch_twin` comme
    poids de recherche. Lean 4 reste l'unique juge des candidats ; tout
    échec du modèle ou du kernel rétablit le coût abstrait fail-soft."""
    costs = _uarch_costs(g, arch) if uarch else None
    if costs is not None:
        ports = _uarch_ports(g, root, arch)
        costs = _uarch_scaled_costs(g, root, costs, ports)
    if _EXTRACT_OPT_IN and len(g.classes) >= _EXTRACT_MIN_CLASSES:
        tree = _run_extract_rust(g, root, max_states, uarch=uarch, arch=arch)
        if tree is not None:
            return tree
    return _extract_dag_exact_py(g, root, max_states, uarch_costs=costs)


def _extract_dag_exact_py(g, root, max_states=4096, uarch_costs=None):
    """Extraction DAG-aware bornée — implémentation Python de référence
    (ex-`extract_dag_exact`, renommé en 0.6.1 pour le branchement Rust P1).

    L'exploration part de `root` et évite les classes mortes. La récurrence
    compte une seule fois les références répétées à une même classe enfant;

    des descendants communs à deux classes enfant distinctes peuvent encore
    être surcomptés, donc cette recherche ne garantit pas le minimum global
    du DAG. Si `max_states` est atteint, repli sur `extract`.
    """
    root = g.find(root)

    class _Budget(Exception):
        pass

    def node_cost(node):
        if node[0] in ("var", "const"):
            return 0
        if uarch_costs is not None:
            return _uarch_node_cost(node, uarch_costs)
        return op_cost(node[0])

    # Fermeture descendante des classes atteignables.
    rel = set()
    stack = [root]
    while stack:
        cid = stack.pop()
        if cid in rel:
            continue
        rel.add(cid)
        for node in g.classes.get(cid, ()):
            if node[0] not in ("var", "const"):
                stack.extend(g.find(k) for k in node[1:])
    # Dijkstra sur les dépendances AND : une classe est extractible depuis un
    # nœud lorsque toutes ses classes enfant ont une borne finie. Le max des
    # bornes enfants reste une borne inférieure même si leurs DAG se recoupent.
    lb = {cid: float("inf") for cid in rel}
    pending = {}
    child_max = {}
    parents = {cid: [] for cid in rel}
    for cid in rel:
        for index, node in enumerate(g.classes.get(cid, ())):
            if node[0] in ("var", "const"):
                lb[cid] = 0
                continue
            children = tuple(dict.fromkeys(g.find(k) for k in node[1:]))
            ref = (cid, index)
            pending[ref] = len(children)
            child_max[ref] = 0
            for child in children:
                parents.setdefault(child, []).append(ref)

    ready = [(0, cid) for cid, cost in lb.items() if cost == 0]
    heapq.heapify(ready)
    while ready:
        cost, child = heapq.heappop(ready)
        if cost != lb[child]:
            continue
        for parent, index in parents.get(child, ()):
            ref = (parent, index)
            pending[ref] -= 1
            child_max[ref] = max(child_max[ref], cost)
            if pending[ref] == 0:
                node = g.classes[parent][index]
                candidate = node_cost(node) + child_max[ref]
                if candidate < lb[parent]:
                    lb[parent] = candidate
                    heapq.heappush(ready, (candidate, parent))

    # ── Exploration descendante, mémoïsée ──
    # solve(cid) : coût minimal de la classe cid (jamais explorée si morte).
    # Chaque classe est décidée une fois. Le score additif est exact seulement
    # lorsque les fermetures des enfants ne se recouvrent pas (hors références
    # au même enfant, dédupliquées ci-dessous).
    chosen = {}
    onstack = set()
    states = [0]

    def solve(cid):
        if cid in chosen:
            return chosen[cid][0]
        if cid in onstack:
            return float("inf")
        states[0] += 1
        if states[0] > max_states:
            raise _Budget()
        onstack.add(cid)
        try:
            best = float("inf")
            best_entry = None
            for node in g.classes.get(cid, ()):
                if node[0] in ("var", "const"):
                    best, best_entry = 0, (0, node)
                    break
                child_ids = list(dict.fromkeys(g.find(k) for k in node[1:]))
                if any(lb.get(c, float("inf")) == float("inf")
                       for c in child_ids):
                    continue
                total = node_cost(node)
                ok = True
                for c in child_ids:
                    ccost = solve(c)
                    if total + ccost >= best:
                        ok = False
                        break
                    total += ccost
                if ok and total < best:
                    best, best_entry = total, (total, node)
        finally:
            onstack.discard(cid)
        if best_entry is None:
            return float("inf")
        chosen[cid] = best_entry
        return best

    try:
        total = solve(root)
    except _Budget:
        return extract(g, root)
    except (RecursionError, KeyError, RuntimeError, ValueError):
        return extract(g, root)

    if root not in chosen or total == float("inf"):
        return extract(g, root)

    # Reconstruction des arbres (enfants déjà décidés).
    trees = {}

    def tree_of(cid):
        if cid in trees:
            return trees[cid]
        node = chosen[cid][1]
        if node[0] in ("var", "const"):
            trees[cid] = node
            return node
        t = (node[0],) + tuple(tree_of(g.find(k)) for k in node[1:])
        trees[cid] = t
        return t

    return tree_of(root)


def _tree_cost(t):
    return 0 if t[0] in ("var", "const") else op_cost(t[0]) + sum(_tree_cost(x) for x in t[1:])


def _tree_size(t):
    return 1 if t[0] in ("var", "const") else 1 + sum(_tree_size(x) for x in t[1:])


def tree_to_prog(e, n_inputs, width=64):
    """Linéarise l'arbre extrait en IR (constantes collectées d'abord)."""
    mask = mask_for(width)
    consts = []
    const_pos = {}

    def collect(x):
        if x[0] == "const":
            v = x[1] & mask
            if v not in const_pos:
                const_pos[v] = len(consts)
                consts.append(v)
        elif x[0] != "var":
            for k in x[1:]:
                collect(k)

    collect(e)
    memo = {}; prog = []

    def const_reg(v):
        # Perf : dict d'index (O(1)) au lieu de consts.index(v) (O(k) par
        # nœud constant → O(k²) par arbre) ; l'ordre d'insertion est conservé.
        v &= mask
        i = const_pos.get(v)
        if i is None:
            i = len(consts)
            const_pos[v] = i
            consts.append(v)
        return n_inputs + i

    def emit(x):
        if x[0] == "var":
            return x[1]
        if x[0] == "const":
            return const_reg(x[1])
        if x in memo:
            return memo[x]
        if x[0] == SELECT:
            prog.append((SELECT, emit(x[1]), emit(x[2]), emit(x[3]), 0))
        elif x[0] in SHIFTS or x[0] == "vshl32":
            r1 = emit(x[1])
            lim = 31 if x[0] == "vshl32" else (width - 1)
            amt = x[2][1] & lim if x[2][0] == "const" else 0
            prog.append((x[0], r1, const_reg(amt), 0, amt))
        elif x[0] == "vpshufb":
            if x[2][0] != "const":
                raise ValueError("vpshufb exige un masque constant")
            prog.append((x[0], emit(x[1]), const_reg(x[2][1]), 0, 0))
        else:
            prog.append((x[0], emit(x[1]), emit(x[2]), 0, 0))
        r = n_inputs + len(consts) + len(prog) - 1
        memo[x] = r
        return r

    emit(e)
    if not prog:
        if e[0] == "var":
            prog.append(("add", e[1], const_reg(0), 0, 0))
        else:
            prog.append(("xor", const_reg(e[1]), const_reg(0), 0, 0))
    return prog, consts


def extract_dag_exact_multi(g, roots, max_states=4096):
    """0.4.6 — extraction multi-racines d'un MÊME e-graph.

    Les racines partagent la fermeture, le Dijkstra de bornes et le solve
    mémoïsé : une e-classe partagée entre plusieurs racines est extraite
    UNE fois et son coût ne compte qu'une fois dans le coût d'union
    (Σ coût du nœud choisi par classe unique). Retourne ([arbre par
    racine], coût d'union) ; repli fail-soft : extraction indépendante par
    racine (extract_dag_exact) — jamais d'échec brutal."""
    if not roots:
        return [], 0

    class _Budget(Exception):
        pass

    try:
        cids = [g.find(r) for r in roots]
        rel = set()
        stack = list(cids)
        while stack:
            cid = stack.pop()
            if cid in rel:
                continue
            rel.add(cid)
            for node in g.classes.get(cid, ()):
                if node[0] not in ("var", "const"):
                    stack.extend(g.find(k) for k in node[1:])
        lb = {cid: float("inf") for cid in rel}
        pending = {}
        child_max = {}
        parents = {cid: [] for cid in rel}
        for cid in rel:
            for index, node in enumerate(g.classes.get(cid, ())):
                if node[0] in ("var", "const"):
                    lb[cid] = 0
                    continue
                children = tuple(dict.fromkeys(g.find(k) for k in node[1:]))
                ref = (cid, index)
                pending[ref] = len(children)
                child_max[ref] = 0
                for child in children:
                    parents.setdefault(child, []).append(ref)
        ready = [(0, cid) for cid, cost in lb.items() if cost == 0]
        heapq.heapify(ready)
        while ready:
            cost, child = heapq.heappop(ready)
            if cost != lb[child]:
                continue
            for parent, index in parents.get(child, ()):
                ref = (parent, index)
                pending[ref] -= 1
                child_max[ref] = max(child_max[ref], cost)
                if pending[ref] == 0:
                    node = g.classes[parent][index]
                    candidate = op_cost(node[0]) + child_max[ref]
                    if candidate < lb[parent]:
                        lb[parent] = candidate
                        heapq.heappush(ready, (candidate, parent))
        chosen = {}
        onstack = set()
        states = [0]

        def solve(cid):
            if cid in chosen:
                return chosen[cid][0]
            if cid in onstack:
                return float("inf")
            states[0] += 1
            if states[0] > max_states:
                raise _Budget()
            onstack.add(cid)
            try:
                best = float("inf")
                best_entry = None
                for node in g.classes.get(cid, ()):
                    if node[0] in ("var", "const"):
                        best, best_entry = 0, (0, node)
                        break
                    child_ids = list(dict.fromkeys(g.find(k)
                                                   for k in node[1:]))
                    if any(lb.get(c, float("inf")) == float("inf")
                           for c in child_ids):
                        continue
                    total = op_cost(node[0])
                    ok = True
                    for c in child_ids:
                        ccost = solve(c)
                        if total + ccost >= best:
                            ok = False
                            break
                        total += ccost
                    if ok and total < best:
                        best, best_entry = total, (total, node)
            finally:
                onstack.discard(cid)
            if best_entry is None:
                return float("inf")
            chosen[cid] = best_entry
            return best

        trees = {}
        for cid in dict.fromkeys(cids):
            if solve(cid) == float("inf"):
                raise _Budget()

        def tree_of(cid):
            if cid in trees:
                return trees[cid]
            node = chosen[cid][1]
            if node[0] in ("var", "const"):
                trees[cid] = node
                return node
            t = (node[0],) + tuple(tree_of(g.find(k)) for k in node[1:])
            trees[cid] = t
            return t

        # Coût d'union : chaque classe (objet d'arbre unique par id) une fois.
        seen = set()
        total = 0

        def walk(t):
            nonlocal total
            if id(t) in seen:
                return
            seen.add(id(t))
            if t[0] not in ("var", "const"):
                total += op_cost(t[0])
                for x in t[1:]:
                    walk(x)

        out = [tree_of(cid) for cid in cids]
        for t in out:
            walk(t)
        return out, total
    except (_Budget, RecursionError, KeyError, RuntimeError,
            ValueError, IndexError):
        trees = [extract_dag_exact(g, r) for r in roots]
        return trees, sum(_tree_cost(t) for t in trees)


def trees_to_prog(trees, n_inputs, width=64):
    """0.4.6 — linéarise PLUSIEURS arbres extraits d'un même e-graph en un
    seul programme IR : constantes collectées d'abord, mémo d'émission
    PARTAGÉ (dédup par id(x)) — un sous-arbre partagé entre racines est
    émis UNE fois. Retourne (prog, consts, regs) : regs[i] = registre
    final de trees[i]."""
    mask = mask_for(width)
    consts = []
    const_pos = {}

    def const_reg(v):
        v &= mask
        i = const_pos.get(v)
        if i is None:
            i = len(consts)
            const_pos[v] = i
            consts.append(v)
        return n_inputs + i

    memo = {}
    prog = []

    def emit(x):
        r = memo.get(id(x))
        if r is not None:
            return r
        if x[0] == "var":
            r = x[1]
        elif x[0] == "const":
            r = const_reg(x[1])
        elif x[0] == SELECT:
            prog.append((SELECT, emit(x[1]), emit(x[2]), emit(x[3]), 0))
            r = n_inputs + len(consts) + len(prog) - 1
        elif x[0] in SHIFTS or x[0] == "vshl32":
            r1 = emit(x[1])
            lim = 31 if x[0] == "vshl32" else (width - 1)
            amt = x[2][1] & lim if x[2][0] == "const" else 0
            prog.append((x[0], r1, const_reg(amt), 0, amt))
            r = n_inputs + len(consts) + len(prog) - 1
        elif x[0] == "vpshufb":
            if x[2][0] != "const":
                raise ValueError("vpshufb exige un masque constant")
            prog.append((x[0], emit(x[1]), const_reg(x[2][1]), 0, 0))
            r = n_inputs + len(consts) + len(prog) - 1
        else:
            prog.append((x[0], emit(x[1]), emit(x[2]), 0, 0))
            r = n_inputs + len(consts) + len(prog) - 1
        memo[id(x)] = r
        return r

    regs = [emit(t) for t in trees]
    return prog, consts, regs


# ── Base de règles auto-apprises (egglog-like, certifiée Lean) ──

def rules_path():
    return os.environ.get("AEGIS_RULES", os.environ.get("V15_RULES",
                          os.path.join(os.path.dirname(os.path.abspath(__file__)),
                                       ".cache", "learned_rules.json")))


_RULES_CACHE = {"path": None, "mtime": None, "rules": []}


def _tree_to_json(t):
    return [t[0]] + ([t[1]] if t[0] in ("var", "const")
                     else [_tree_to_json(k) for k in t[1:]])


def _json_to_tree(j):
    if j[0] in ("var", "const"):
        return (j[0], int(j[1]))
    return (j[0],) + tuple(_json_to_tree(k) for k in j[1:])


def _rule_widths(r):
    """B5/0.4.7 : largeurs applicables — 'any' seulement si preuve
    paramétrique OK (scope PARAMETRIC_LEAN_OK ; POLYMORPHIC_LEAN_OK =
    ancien nom du même certificat, compat des règles déjà enregistrées)."""
    if r.get("width") == "any" and r.get("proof_scope") in (
            "PARAMETRIC_LEAN_OK", "POLYMORPHIC_LEAN_OK"):
        return None  # toutes largeurs
    ws = r.get("widths")
    if isinstance(ws, list) and ws:
        return set(int(w) for w in ws)
    w = r.get("width")
    return {int(w)} if isinstance(w, int) else set()


def load_rules():
    path = rules_path()
    try:
        mtime = os.path.getmtime(path)
    except OSError:
        _RULES_CACHE.update(path=path, mtime=None, rules=[])
        return []
    if _RULES_CACHE["path"] == path and _RULES_CACHE["mtime"] == mtime:
        return _RULES_CACHE["rules"]
    rules = []
    schemas = []
    try:
        with open(path, encoding="utf-8") as f:
            data = json.load(f)
        for r in data.get("rules", []):
            if (r.get("rules_version") != RULES_VERSION
                    or r.get("ir_semantics_version") != IR_SEMANTICS_VERSION):
                continue
            r = dict(r)
            if r.get("kind") == "schema":
                continue
            r["lhs"] = _json_to_tree(r["lhs"])
            r["rhs"] = _json_to_tree(r["rhs"])
            rules.append(r)
        for sch in data.get("schemas", []):
            if (sch.get("rules_version") != RULES_VERSION
                    or sch.get("ir_semantics_version") != IR_SEMANTICS_VERSION):
                continue
            schemas.append(dict(sch))
    except (OSError, ValueError, KeyError, TypeError, IndexError):
        rules = []
        schemas = []
    _RULES_CACHE.update(path=path, mtime=mtime, rules=rules, schemas=schemas)
    return rules


def load_schemas():
    """Schémas paramétriques B2 (clé séparée, largeurs prouvées héritées)."""
    load_rules()
    return _RULES_CACHE.get("schemas", [])


def _spec_tree(prog, consts, n_inputs, width):
    g = EGraph(width)
    root = g.from_ir(prog, consts, n_inputs)
    return extract(g, root)


# ── B2 : abstraction de constantes (schémas paramétriques) ──

def _detect_schemas(lhs, rhs, width):
    """Détecte les relations structurelles généralisables :
       mul(v, 2^k) → shl(v, k)   et   or(shl(v,c1), lshr(v,c2)) → rotl(v,c1)
       avec c1 + c2 == width. Ces schémas sont des identités de Z/2^w pour
       TOUTE largeur ; le candidat produit reste re-vérifié par les oracles.
    """
    out = []
    if (lhs[0] == "mul" and rhs[0] == "shl"
            and lhs[2][0] == "const" and rhs[2][0] == "const"):
        c1, c2 = lhs[2][1], rhs[2][1]
        if c1 > 0 and (c1 & (c1 - 1)) == 0 and c1 == (1 << c2) and lhs[1] == rhs[1]:
            out.append({"kind": "schema", "schema": "mul_pow2"})
    if lhs[0] == "or" and rhs[0] in ("rotl", "rotr"):
        a, b = lhs[1], lhs[2]
        for (s, l) in ((a, b), (b, a)):
            if (s[0] == "shl" and l[0] == "lshr" and s[1] == l[1]
                    and s[2][0] == "const" and l[2][0] == "const"):
                c1, c2 = s[2][1], l[2][1]
                if c1 != 0 and c1 + c2 == width and rhs[1] == s[1]:
                    out.append({"kind": "schema", "schema": "rot_merge"})
    return out


def _apply_schema(r, tree, width):
    """Instancie un schéma paramétrique sur l'arbre courant (ou None)."""
    kind = r.get("schema")
    if kind == "mul_pow2" and tree[0] == "mul" and tree[2][0] == "const":
        c = tree[2][1] & mask_for(width)
        if c > 0 and (c & (c - 1)) == 0:
            k = c.bit_length() - 1
            if k < width:
                return (tree[0].replace("mul", "shl"), tree[1], ("const", k))
        return None
    if kind == "rot_merge" and tree[0] == "or":
        for (s, l) in ((tree[1], tree[2]), (tree[2], tree[1])):
            if (s[0] == "shl" and l[0] == "lshr" and s[1] == l[1]
                    and s[2][0] == "const" and l[2][0] == "const"):
                c1 = s[2][1] & (width - 1)
                c2 = l[2][1] & (width - 1)
                if c1 != 0 and (c1 + c2) % width == 0:
                    return ("rotl", s[1], ("const", c1))
    return None


def record_rule(name, spec_prog, spec_consts, cand_prog, cand_consts,
                n_inputs, lean_code, width=64, widths=None, proof_scope=None):
    """Enregistre une règle — UNIQUEMENT après preuve Lean OK.

    B5 : `widths` = liste des largeurs réellement prouvées ; `proof_scope`
    ne vaut "PARAMETRIC_LEAN_OK" que si la preuve générique ∀w a réussi.
    B2 : les schémas paramétriques détectés sont enregistrés à part.
    """
    lhs = _spec_tree(spec_prog, spec_consts, n_inputs, width)
    rhs = _spec_tree(cand_prog, cand_consts, n_inputs, width)
    ws = sorted(set(int(w) for w in (widths or [width])))
    scope = proof_scope or "WIDTHS_LEAN_OK"
    import hashlib
    key = hashlib.sha256(json.dumps(
        [_tree_to_json(lhs), _tree_to_json(rhs), ws, scope, n_inputs],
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
    added = False
    if not any(r.get("key") == key for r in data["rules"]):
        data["rules"].append({
            "key": key, "name": name, "width": ws[0] if len(ws) == 1 else "any",
            "widths": ws, "proof_scope": scope, "n_inputs": n_inputs,
            "lhs": _tree_to_json(lhs), "rhs": _tree_to_json(rhs),
            "lean_sha": hashlib.sha256(lean_code.encode()).hexdigest(),
            "rules_version": RULES_VERSION,
            "ir_semantics_version": IR_SEMANTICS_VERSION,
            "proof_status": "LEAN_OK",
        })
        added = True
    # B2 : les schémas vivent dans une clé séparée ("schemas") — ils ne
    # comptent PAS dans les règles (contrat load_rules/dédup V17) et ils
    # héritent des largeurs RÉELLEMENT prouvées de la règle parente (B5 :
    # aucune application hors preuve, cf. test_width_mismatch_not_applied).
    for sch in _detect_schemas(lhs, rhs, width):
        import hashlib
        skey = hashlib.sha256(json.dumps([sch, scope], sort_keys=True).encode()).hexdigest()
        data.setdefault("schemas", [])
        if any(r.get("key") == skey for r in data["schemas"]):
            continue
        data["schemas"].append(dict(sch, key=skey, name=name + "_schema",
                                    widths=ws,
                                    lean_sha=hashlib.sha256(lean_code.encode()).hexdigest(),
                                    rules_version=RULES_VERSION,
                                    ir_semantics_version=IR_SEMANTICS_VERSION,
                                    proof_status="LEAN_OK"))
        added = True
    if not added:
        return False
    data["rules"] = data["rules"][-MAX_RULES:]
    if data.get("schemas"):
        data["schemas"] = data["schemas"][-MAX_RULES:]
    os.makedirs(os.path.dirname(path) or ".", exist_ok=True)
    import tempfile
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
    _RULES_CACHE.update(path=None, mtime=None, rules=[], schemas=[])
    return True


def match_tree(pat, tree, binds):
    """Match structurel : ('var',i) lie un sous-arbre (cohérent), ('const',c)
    exige l'égalité exacte, opérateurs commutatifs essayés dans les deux ordres."""
    if pat[0] == "var":
        i = pat[1]
        if i in binds:
            return binds if binds[i] == tree else None
        out = dict(binds); out[i] = tree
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
    """Étage 0 bis (< 1 ms) : meilleure règle/schéma applicable, moins cher.
    Le candidat est ENSUITE re-vérifié par la chaîne complète — jamais cru."""
    try:
        rules = load_rules()
        if not rules:
            return None
        tree = _spec_tree(prog, consts, n_inputs, width)
        cur_cost = sum(op_cost(p[0]) for p in prog)
        best = None

        def consider(rhs):
            nonlocal best
            if rhs is None or _tree_cost(rhs) >= cur_cost:
                return
            try:
                p2, c2 = tree_to_prog(rhs, n_inputs, width)
            except (ValueError, KeyError, IndexError):
                return
            cost2 = sum(op_cost(p[0]) for p in p2)
            if cost2 < cur_cost and (best is None or cost2 < best[2]):
                best = (p2, c2, cost2)

        for sch in load_schemas():
            sws = sch.get("widths")
            if sws is not None and width not in sws:
                continue
            consider(_apply_schema(sch, tree, width))
        for r in rules:
            ws = _rule_widths(r)
            if ws is not None and width not in ws:
                continue
            binds = match_tree(r["lhs"], tree, {})
            if binds is None:
                continue
            try:
                consider(instantiate(r["rhs"], binds))
            except (ValueError, KeyError, IndexError):
                continue
        return best
    except Exception:
        return None


def optimize_ir(prog, consts, n_inputs, max_rounds=MAX_ROUNDS, width=64,
                semantic=True):
    """Étage 0 : règles apprises (instantané) + e-graph (saturation + B1).
    Retourne (prog2, consts2, cost2) si STRICTEMENT moins cher, sinon None."""
    cur_cost = sum(op_cost(p[0]) for p in prog)
    best = apply_learned(prog, consts, n_inputs, width)
    # Pré-résolution des multiplicateurs constants utiles ici aussi :
    # optimize_ir est appelé directement hors pipeline. warmup ne lance un
    # BFS que pour les constantes réellement utilisées par un nœud mul.
    try:
        from const_mul import warmup as _cm_warmup
        _cm_warmup(prog, consts, n_inputs, width=width)
    except Exception:
        pass
    try:
        g = EGraph(width)
        root = g.from_ir(prog, consts, n_inputs)
        saturate(g, max_rounds=max_rounds, semantic=semantic)
        tree = extract_dag_exact(g, root)
        if _tree_cost(tree) < cur_cost:
            prog2, consts2 = tree_to_prog(tree, n_inputs, width)
            cost2 = sum(op_cost(p[0]) for p in prog2)
            if cost2 < cur_cost and (best is None or cost2 < best[2]):
                best = (prog2, consts2, cost2)
    except (ValueError, RuntimeError):
        pass
    # 0.4.6 — générateur branchless (templates min/max/abs/cmask) : le
    # suffixe select(icmp) final est réécrit en forme masque arithmétique.
    # Candidat comme les autres : seule la preuve Lean 4 aval le retient.
    try:
        from branchless import rewrite_suffix
        cand = rewrite_suffix(prog, consts, n_inputs, width)
        if cand is not None:
            prog3, consts3 = cand
            cost3 = sum(op_cost(p[0]) for p in prog3)
            if cost3 < cur_cost and (best is None or cost3 < best[2]):
                best = (prog3, consts3, cost3)
    except Exception:
        pass
    return best
