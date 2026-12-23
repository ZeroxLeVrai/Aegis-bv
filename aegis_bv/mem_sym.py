"""0.4.5 roadmap 3 — mémoire symbolique (Load / Store / GEP) dans Lean 4.

Modèle : tableau symbolique `mem : BitVec 64 → BitVec 64` (une entrée par
mot machine de 64 bits, adresses en octets). Les certificats Lean prouvent
les trois identités du modèle :
  * store-load forwarding : (store mem p v) p = v ;
  * déterminisme de la lecture : mem p = mem p (lectures redondantes) ;
  * non-aliasing : p ≠ q → (store mem p v) q = mem q.

La réécriture IR (forwarding + élimination de lectures redondantes) est
FAIL-CLOSED : elle n'est appliquée que si `certify_memory_model` retourne
OK (Lean 4 réel, sans sorry) — sans Lean, aucune réécriture mémoire, et le
rapport le signale honnêtement. La détection des candidats utilise le
parseur AST (ll_ast) ; le modèle octet (BitVec 64 → BitVec 8) sert à
l'évaluation Python (SymMem) et au contrôle d'aliasing partiel.

Aucune décision de sémantique ici sans certificat : le module est un
GÉNÉRATEUR de candidats de réécriture, jamais un juge.
"""
import re

_LEAN_MEM = """\
def @N@_store64 (m : BitVec 64 → BitVec 64) (p : BitVec 64)
    (v : BitVec 64) : BitVec 64 → BitVec 64 :=
  fun a => if a = p then v else m a

theorem @N@_store_load_fwd (m : BitVec 64 → BitVec 64) (p v : BitVec 64) :
    @N@_store64 m p v p = v := by
  simp [@N@_store64]

theorem @N@_load_determ (m : BitVec 64 → BitVec 64) (p : BitVec 64) :
    m p = m p := rfl

theorem @N@_no_alias (m : BitVec 64 → BitVec 64) (p q v : BitVec 64)
    (h : p ≠ q) : @N@_store64 m p v q = m q := by
  simp only [@N@_store64]
  rw [if_neg (Ne.symm h)]

theorem @N@_gep64 (p i : BitVec 64) :
    p + i * 8 = p + 8 * i := by
  bv_decide

#print axioms @N@_store_load_fwd
#print axioms @N@_load_determ
#print axioms @N@_no_alias
#print axioms @N@_gep64
"""

_LOAD_RE = re.compile(
    r"^%([\w.$]+) = load i(\d+) , ptr %([\w.$]+)(?: , align \d+)?$")
_STORE_RE = re.compile(
    r"^store i(\d+) (%[\w.$]+|-?\d+|true|false|null) , ptr %([\w.$]+)"
    r"(?: , align \d+)?$")
_MEM_BARRIERS = {"call", "atomicrmw", "cmpxchg", "fence", "va_arg",
                 "other", "landingpad", "invoke"}


def memory_model_lean(name="aegis_mem"):
    """Certificat Lean du modèle mémoire (store-load forwarding,
    déterminisme de lecture, non-aliasing, commutativité GEP)."""
    from lean_judge import LEAN_HEADER, _validate_name
    _validate_name(name)
    return LEAN_HEADER + "\n" + _LEAN_MEM.replace("@N@", name)


def certify_memory_model(name="aegis_mem", timeout=120):
    """Prouve le modèle mémoire par Lean 4 — (status, info, dt), fail-closed
    (OK seulement sans sorry ni axiome non listé)."""
    from lean_judge import run_lean
    return run_lean(memory_model_lean(name), name + ".lean",
                    arity=0, timeout=timeout)


def gep_offset(elem_size, indices):
    """Décalage (en octets) d'un getelementptr inbounds à indices constants :
    sum(idx_k * sizeof(ty_k)) — l'arithmétique de pointeurs est linéaire."""
    off = 0
    scale = elem_size
    for idx in indices:
        if not isinstance(idx, int):
            return None
        off += idx * scale
        scale = scale  # les tailles des types agrégés restent à l'appelant
    return off


class SymMem:
    """Mémoire symbolique octet (BitVec 64 → BitVec 8) côté Python :
    suit les stores (adresse, valeur, taille) pour évaluer si un load est
    ENTIELLEMENT couvert par un store antérieur au même mot."""

    def __init__(self):
        self.stores = []

    def store64(self, p, v, size=8):
        self.stores.append((p, v, size))

    def load64(self, p, size=8):
        """Valeur du load : celle du dernier store couvrant exactement
        [p, p+size), None si symbolique ou couverture partielle."""
        for q, v, sz in reversed(self.stores):
            if q == p and sz == size:
                return v
            if not (q + sz <= p or p + size <= q):
                return None
        return None


def _block_ptr_bases(block, noalias_params):
    """Résolution des bases `noalias` des pointeurs d'un bloc : un pointeur
    défini par getelementptr hérite de la base de son opérande pointeur ;
    un paramètre noalias est sa propre base. Point fixe (GEP en chaîne).
    Les pointeurs issus d'autres définitions (load, call, …) restent hors
    carte : base inconnue = raisonnement conservative."""
    base = {p: p for p in noalias_params}
    changed = True
    while changed:
        changed = False
        for inst in block.insts:
            if inst.op != "getelementptr" or not inst.dst or not inst.ops:
                continue
            if inst.dst in base:
                continue
            ptr = inst.ops[0].strip()
            if ptr.startswith("ptr "):
                ptr = ptr[4:].strip()
            if not ptr.startswith("%"):
                continue
            src = base.get(ptr[1:])
            if src is not None:
                base[inst.dst] = src
                changed = True
    return base


def _ptr_base(ptr, bases, noalias_params):
    # les regex load/store capturent le nom SSA SANS '%' ; les opérandes
    # GEP le portent — normaliser ici.
    name = ptr[1:] if ptr.startswith("%") else ptr
    if not name:
        return None
    if name in noalias_params:
        return name
    return bases.get(name)


def _block_geps(block):
    geps = {}
    for inst in block.insts:
        if inst.op != "getelementptr" or not inst.dst:
            continue
        if inst.dst in geps:
            geps[inst.dst] = None
        else:
            geps[inst.dst] = inst
    return geps


def _gep_ptr_name(inst):
    if not inst.ops:
        return None
    op = inst.ops[0].strip()
    if not op.startswith("ptr "):
        return None
    name = op[4:].strip()
    if not re.fullmatch(r"%[-\w.$]+", name):
        return None
    return name[1:]


def _gep_constant_offset(inst):
    if inst.type.kind != "int" or inst.type.size is None \
            or inst.type.size <= 0 or inst.type.size % 8:
        return None
    if len(inst.ops) != 2:
        return None
    m = re.fullmatch(r"i\d+\s+([+-]?(?:0x[0-9a-fA-F]+|\d+))",
                     inst.ops[1].strip())
    if not m:
        return None
    text = m.group(1)
    try:
        index = int(text, 0)
    except ValueError:
        try:
            index = int(text, 10)
        except ValueError:
            return None
    return index * (inst.type.size // 8)


def _pointer_address_key(ptr, geps, param_names, memo, visiting):
    name = ptr[1:] if ptr.startswith("%") else ptr
    if not name or name in geps and name in param_names:
        return None
    if name in param_names:
        return name, 0
    if name in memo:
        return memo[name]
    if name in visiting:
        return None
    inst = geps.get(name)
    if inst is None:
        return None
    visiting.add(name)
    try:
        base = _gep_ptr_name(inst)
        offset = _gep_constant_offset(inst)
        base_key = _pointer_address_key(
            base, geps, param_names, memo, visiting) if base else None
        key = (base_key[0], base_key[1] + offset) \
            if base_key is not None and offset is not None else None
        memo[name] = key
        return key
    finally:
        visiting.remove(name)


def _memory_typed_index_key(operand, defined_types):
    match = re.fullmatch(
        r"(i\d+)\s+(%[\w.$]+|-?(?:0x[0-9a-fA-F]+|\d+))",
        operand.strip())
    if match is None:
        return None
    type_name, value = match.groups()
    if value.startswith("%"):
        name = value[1:]
        defined = defined_types.get(name)
        if defined is None or repr(defined) != type_name:
            return None
        return type_name, ("var", name)
    try:
        number = int(value, 0)
    except ValueError:
        try:
            number = int(value, 10)
        except ValueError:
            return None
    return type_name, ("const", number)


def _pointer_symbolic_key(ptr, geps, param_names, defined_types, memo,
                          visiting):
    name = ptr[1:] if ptr.startswith("%") else ptr
    if not name:
        return None
    if name in param_names:
        return "param", name
    if name in memo:
        return memo[name]
    if name in visiting:
        return None
    inst = geps.get(name)
    if inst is None:
        return None
    base = _gep_ptr_name(inst)
    if base is None:
        return None
    visiting.add(name)
    try:
        base_key = _pointer_symbolic_key(
            base, geps, param_names, defined_types, memo, visiting)
        if base_key is None:
            base_key = _pointer_address_key(
                base, geps, param_names, {}, set())
        if base_key is None:
            return None
        indices = []
        symbolic = False
        for operand in inst.ops[1:]:
            index = _memory_typed_index_key(operand, defined_types)
            if index is None:
                return None
            symbolic = symbolic or index[1][0] == "var"
            indices.append(index)
        if not symbolic:
            return None
        key = ("symbolic", base_key, repr(inst.type),
               tuple(sorted(inst.flags)), tuple(indices))
        memo[name] = key
        return key
    finally:
        visiting.remove(name)


def memory_candidates(func):
    """Candidats de réécriture mémoire d'une fonction (un bloc à la fois,
    aucune hypothèse inter-blocs) : store-load forwarding et élimination de
    lectures redondantes. Chaque candidat : dict(kind, line (physique 1-based),
    dst, repl, span). Un store, un call ou une instruction inconnue
    invalident tout ; un load n'invalide rien (il ne modifie pas la
    mémoire).

    0.4.9 — raisonnement `noalias` : un store via un pointeur dont la base
    est un paramètre `noalias` ne peut chevaucher ni les accès via une
    AUTRE base `noalias`, ni les accès à base inconnue ; il n'invalide donc
    ni le forwarding vers ces pointeurs, ni (réciproquement) le sien face
    à un store d'une autre base `noalias`. Toute autre combinaison (base
    inconnue, même base) reste conservative : invalidation.

    Les GEP scalaires à un seul indice entier constant sont canonicalisés
    en `(racine, offset_en_octets)`, y compris en chaîne. Les indices SSA
    typés sont admis seulement lorsqu'ils sont identiques, avec la même base,
    le même type de GEP et les mêmes flags ; les indices différents et les types
    incompatibles sont refusés, et des bases différentes ne sont jamais fusionnées."""
    out = []
    for b in func.blocks:
        valid_stores = []
        valid_load = None
        bases = _block_ptr_bases(b, func.noalias_params)
        geps = _block_geps(b)
        param_names = {name for name, ty in func.params
                       if name and ty.kind == "ptr"}
        defined_types = func.def_types()
        address_memo = {}
        symbolic_memo = {}
        for inst in b.insts:
            if inst.op == "load":
                if inst.line_first != inst.line_last:
                    valid_stores = []
                    valid_load = None
                    continue
                norm = re.sub(r"\s+", " ", inst.text).strip()
                m = _LOAD_RE.match(norm)
                if not m:
                    valid_stores = []
                    valid_load = None
                    continue
                dst, w, ptr = m.group(1), m.group(2), m.group(3)
                ptr_key = _pointer_address_key(
                    ptr, geps, param_names, address_memo, set())
                ptr_symbolic_key = _pointer_symbolic_key(
                    ptr, geps, param_names, defined_types, symbolic_memo, set())
                fwd = None
                for q, val, sw, _base, store_key, store_symbolic_key in reversed(
                        valid_stores):
                    same_address = q == ptr or (
                        ptr_key is not None and ptr_key == store_key) or (
                        ptr_symbolic_key is not None
                        and ptr_symbolic_key == store_symbolic_key)
                    if sw == w and same_address:
                        fwd = (val, w)
                        break
                if fwd:
                    out.append({"kind": "forward",
                                "line": inst.line_first, "dst": dst,
                                "repl": fwd[0], "ptr": ptr,
                                "w": w})
                    valid_load = (ptr, dst, w, ptr_key, ptr_symbolic_key)
                    continue
                if valid_load and valid_load[2] == w and (
                        valid_load[0] == ptr
                        or ptr_key is not None and valid_load[3] == ptr_key
                        or ptr_symbolic_key is not None
                        and valid_load[4] == ptr_symbolic_key):
                    out.append({"kind": "redundant",
                                "line": inst.line_first, "dst": dst,
                                "repl": "%" + valid_load[1], "ptr": ptr,
                                "w": w})
                    valid_load = (ptr, dst, w, ptr_key, ptr_symbolic_key)
                    continue
                valid_load = (ptr, dst, w, ptr_key, ptr_symbolic_key)
            elif inst.op == "store":
                norm = re.sub(r"\s+", " ", inst.text).strip()
                m = _STORE_RE.match(norm)
                if not m:
                    valid_stores = []
                    valid_load = None
                    continue
                new_ptr, new_val, new_w = (m.group(3), m.group(2),
                                           m.group(1))
                new_base = _ptr_base(new_ptr, bases, func.noalias_params)
                new_key = _pointer_address_key(
                    new_ptr, geps, param_names, address_memo, set())
                new_symbolic_key = _pointer_symbolic_key(
                    new_ptr, geps, param_names, defined_types, symbolic_memo,
                    set())
                if new_base is not None:
                    valid_stores = [s for s in valid_stores
                                    if s[3] is not None
                                    and s[3] != new_base]
                else:
                    valid_stores = []
                valid_stores.append(
                    (new_ptr, new_val, new_w, new_base, new_key,
                     new_symbolic_key))
                valid_load = None
            elif inst.op in _MEM_BARRIERS:
                valid_stores = []
                valid_load = None
    return out


def rewrite_memory(text, candidates_per_func):
    """Applique les candidats au texte : les lignes de load candidates sont
    supprimées et %dst renommé en %repl DANS LA FONCTION (noms SSA locaux).
    Les renames sont appliqués du bas vers le haut pour que les chaînes
    (forward d'un load lui-même forwardé) se composent. Les fonctions avec
    commentaire (`;`) sont écartées par prudence (un nom %x en commentaire
    serait renommé à tort). Retourne (nouveau_texte, [(func, kind)])."""
    from ll_ast import _line_offsets
    if not candidates_per_func:
        return text, []
    starts = _line_offsets(text)
    nlines = len(starts)
    new_text = text
    applied = []
    for fname, (fl, ll, cands) in sorted(candidates_per_func.items(),
                                         key=lambda kv: -kv[1][0]):
        s = starts[fl - 1]
        e = starts[ll] - 1 if ll < nlines else len(text)
        while e > s and new_text[e - 1] in "\r\n":
            e -= 1
        seg = new_text[s:e]
        if ";" in seg:
            continue
        lines = seg.split("\n")
        del_idx = {c["line"] - fl for c in cands}
        for c in reversed(cands):
            pat = re.compile(r"%(" + re.escape(c["dst"]) + r")(?![\w.])")
            lines = [ln if i in del_idx else pat.sub(c["repl"], ln)
                     for i, ln in enumerate(lines)]
        lines = [ln for i, ln in enumerate(lines) if i not in del_idx]
        new_text = new_text[:s] + "\n".join(lines) + new_text[e:]
        applied.extend((fname, c["kind"]) for c in cands)
    return new_text, applied


# ── 0.5.1 — SROA pile (alloca non échappés) ──────────────────────────────────
#
# Réduction Scalaire de Remplacement d'Aggrégats, version pile locale : une
# `alloca i32` / `alloca i64` dont le pointeur NE S'ÉCHAPPE JAMAIS (aucun
# `call`, aucun `store ptr %p`, aucun `ret`/`gep`/`phi`/conversion, aucun
# usage hors de son bloc) est remplacé par une valeur SSA directe : chaque
# `load` reçoit la valeur du dernier `store` antérieur (même largeur), les
# `store` et l'`alloca` sont supprimés. La légalité (store-load forwarding
# sur une cellule mono-adresse) est celle du modèle mémoire Lean 4
# `store_load_fwd` : la passe est donc GAGÉE sur `certify_memory_model`,
# comme le forwarding — sans certificat, texte INCHANGÉ (fail-closed).

_ALLOCA_RE = re.compile(
    r"^(?:%[\w.$]+ = )?alloca i(32|64)(?: , align \d+)?$")


def sroa_candidates(func):
    """Candidats SROA d'une fonction : un par `alloca` scalaire non échappé
    mono-bloc. Chaque candidat : dict(alloca_line, del (lignes physiques à
    supprimer), renames {dst de load: valeur SSA de remplacement}, w).
    Tout échappement (call, store du pointeur, ret, gep, phi, conversion,
    usage hors bloc, volatile, largeur différente, lecture avant écriture)
    rejette l'`alloca` — conservative par construction."""
    out = []
    param_names = {n for n, _t in func.params if n}
    for b in func.blocks:
        allocas = []
        for inst in b.insts:
            if inst.op != "alloca" or not inst.dst:
                continue
            norm = re.sub(r"\s+", " ", inst.text).strip()
            m = _ALLOCA_RE.match(norm)
            if not m:
                continue
            allocas.append((inst.dst, int(m.group(1)), inst.line_first))
        if not allocas:
            continue
        for pname, w, aline in allocas:
            if pname in param_names or aline is None:
                continue
            pat = re.compile("%" + re.escape(pname) + r"(?![\w.$])")
            accesses = []
            escaped = False
            for bb in func.blocks:
                for inst in bb.insts:
                    if inst is None or not inst.text:
                        continue
                    if inst.op == "alloca" and inst.dst == pname:
                        continue
                    if not pat.search(inst.text):
                        continue
                    if bb is not b:
                        escaped = True
                        break
                    norm = re.sub(r"\s+", " ", inst.text).strip()
                    if "volatile" in norm or "atomic" in norm:
                        escaped = True
                        break
                    if inst.op == "load":
                        m = _LOAD_RE.match(norm)
                        if not m or m.group(3) != pname \
                                or int(m.group(2)) != w:
                            escaped = True
                            break
                        accesses.append(("load", inst.line_first, m.group(1)))
                    elif inst.op == "store":
                        m = _STORE_RE.match(norm)
                        if not m or m.group(3) != pname \
                                or int(m.group(1)) != w \
                                or m.group(2) == "%" + pname:
                            escaped = True
                            break
                        accesses.append(("store", inst.line_first,
                                         m.group(2)))
                    else:
                        escaped = True
                        break
                if escaped:
                    break
            if escaped or not accesses:
                continue
            accesses.sort(key=lambda a: a[1])
            if accesses[0][0] != "store":
                continue
            cur = None
            del_lines = [aline]
            renames = []
            ok = True
            for kind, line, val in accesses:
                if kind == "store":
                    cur = val
                    del_lines.append(line)
                else:
                    if cur is None:
                        ok = False
                        break
                    renames.append((line, val, cur))
                    del_lines.append(line)
            if ok:
                out.append({"alloca_line": aline, "del": sorted(del_lines),
                            "renames": renames, "w": w})
    return out


def sroa_rewrite(text, candidates_per_func):
    """Applique les candidats SROA au texte : suppression des lignes
    (`alloca`, `store`, `load`) et renommage SSA des dst de load vers la
    valeur stockée, du bas vers le haut pour composer les chaînes. Les
    fonctions avec commentaire (`;`) sont écartées par prudence. Retourne
    (nouveau_texte, nombre d'allocas réécrites)."""
    from ll_ast import _line_offsets
    if not candidates_per_func:
        return text, 0
    starts = _line_offsets(text)
    nlines = len(starts)
    new_text = text
    n = 0
    for fname, (fl, ll, cands) in sorted(candidates_per_func.items(),
                                         key=lambda kv: -kv[1][0]):
        s = starts[fl - 1]
        e = starts[ll] - 1 if ll < nlines else len(text)
        while e > s and new_text[e - 1] in "\r\n":
            e -= 1
        seg = new_text[s:e]
        if ";" in seg:
            continue
        lines = seg.split("\n")
        del_idx = set()
        renames = []
        for c in cands:
            del_idx.update(l - fl for l in c["del"])
            renames.extend(c["renames"])
        for _line, dst, repl in sorted(renames, key=lambda r: -r[0]):
            pat = re.compile("%(" + re.escape(dst) + r")(?![\w.$])")
            lines = [ln if i in del_idx else pat.sub(repl, ln)
                     for i, ln in enumerate(lines)]
        lines = [ln for i, ln in enumerate(lines) if i not in del_idx]
        new_seg = "\n".join(lines)
        if new_seg == seg:
            continue
        new_text = new_text[:s] + new_seg + new_text[e:]
        n += len(cands)
    return new_text, n


def sroa_pass(text, certify=None, verbose=False):
    """Passe SROA pile : certificat Lean du modèle mémoire (store-load
    forwarding sur cellule unique), puis candidats et réécriture.
    FAIL-CLOSED : sans Lean (ou certificat non prouvé), texte INCHANGÉ.
    Retourne (nouveau_texte, rapport)."""
    report = {"sroa": 0, "cert": "SKIPPED"}
    if certify is None:
        import os
        if os.environ.get("AEGIS_MEM") == "0":
            return text, report
        status, _info, _dt = certify_memory_model()
        if status != "OK":
            report["cert"] = status or "NO_LEAN"
            if verbose:
                print(f"  ▶ passe SROA : certificat non prouvé "
                      f"({report['cert']}) — aucune réécriture")
            return text, report
    report["cert"] = "OK"
    try:
        from ll_ast import parse_module
        mod = parse_module(text)
    except Exception:
        return text, report
    per_func = {}
    for f in mod.functions:
        if f.line_first is None or f.line_last is None \
                or f.line_last <= f.line_first:
            continue
        cands = sroa_candidates(f)
        if cands:
            per_func[f.name] = (f.line_first, f.line_last, cands)
    if not per_func:
        return text, report
    new_text, n = sroa_rewrite(text, per_func)
    if new_text == text:
        return text, report
    report["sroa"] = n
    return new_text, report


def lut_fold_pass(text, verbose=False):
    """0.5.0 — pré-passe de pliage des tables de constantes (LUT) : les
    loads sur des globaux `constant` indexés par une expression PROUVÉE
    in-bounds deviennent des arbres de select purs (ll_ast.fold_constant_luts).
    Après pliage, ces loads ne sont plus des barrières mémoire : la passe
    de forwarding ci-dessous voit un flux purement SSA. Fail-closed :
    index non prouvé, table mutable ou non littérale → texte inchangé."""
    try:
        from ll_ast import fold_constant_luts
    except Exception:
        return text, 0
    new_text, n = fold_constant_luts(text)
    if verbose and n:
        print(f"  ▶ passe LUT : {n} table(s) de constantes pliée(s)")
    return new_text, n


def bounded_memory_loops_pass(text, certifier=None, verbose=False):
    """Expose la passe de déroulage borné sans changer les autres passes."""
    try:
        from .mem_loops import bounded_memory_pass
    except ImportError:
        from mem_loops import bounded_memory_pass
    return bounded_memory_pass(text, certifier=certifier, verbose=verbose)


def memory_pass(text, certify=None, verbose=False):
    """Passe mémoire complète : certificat Lean du modèle mémoire, puis
    candidats (forwarding + lectures redondantes) et réécriture.

    0.5.0 : le pliage LUT est exécuté AVANT la collecte des candidats —
    un load de table constante plié disparaît (aucune barrière résiduelle).
    FAIL-CLOSED : sans Lean (ou si le certificat ne prouve pas), le texte
    est rendu INCHANGÉ avec cert="NO_LEAN" ou le statut d'échec. Retourne
    (nouveau_texte, rapport)."""
    report = {"forward": 0, "redundant": 0, "lut": 0, "sroa": 0,
              "bounded_unroll": 0, "bounded_cert": "SKIPPED",
              "cert": "SKIPPED"}
    if certify is None:
        import os
        if os.environ.get("AEGIS_MEM") == "0":
            return text, report
        from mem_sym import certify_memory_model
        status, _info, _dt = certify_memory_model()
        if status != "OK":
            report["cert"] = status or "NO_LEAN"
            if verbose:
                print(f"  ▶ passe mémoire : certificat non prouvé "
                      f"({report['cert']}) — aucune réécriture mémoire")
            return text, report
    report["cert"] = "OK"
    try:
        text, bounded = bounded_memory_loops_pass(text, verbose=verbose)
        report["bounded_unroll"] = bounded.get("unrolled", 0)
        report["bounded_cert"] = bounded.get("status", "ERROR")
    except Exception:
        report["bounded_cert"] = "ERROR"
    text, report["lut"] = lut_fold_pass(text, verbose=verbose)
    text, sroa_rep = sroa_pass(text, certify=True, verbose=verbose)
    report["sroa"] = sroa_rep["sroa"]
    try:
        from ll_ast import parse_module
        mod = parse_module(text)
    except Exception:
        return text, report
    per_func = {}
    for f in mod.functions:
        if f.line_first is None or f.line_last is None \
                or f.line_last <= f.line_first:
            continue
        cands = memory_candidates(f)
        if cands:
            per_func[f.name] = (f.line_first, f.line_last, cands)
    if not per_func:
        return text, report
    new_text, applied = rewrite_memory(text, per_func)
    if new_text == text:
        return text, report
    report["forward"] = sum(1 for _f, k in applied if k == "forward")
    report["redundant"] = sum(1 for _f, k in applied if k == "redundant")
    return new_text, report
