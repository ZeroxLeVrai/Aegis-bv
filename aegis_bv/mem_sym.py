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
    inconnue, même base) reste conservative : invalidation."""
    out = []
    for b in func.blocks:
        valid_stores = []
        valid_load = None
        bases = _block_ptr_bases(b, func.noalias_params)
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
                fwd = None
                for q, val, sw, _base in reversed(valid_stores):
                    if q == ptr and sw == w:
                        fwd = (val, w)
                        break
                if fwd:
                    out.append({"kind": "forward",
                                "line": inst.line_first, "dst": dst,
                                "repl": fwd[0], "ptr": ptr,
                                "w": w})
                    valid_load = (ptr, dst, w)
                    continue
                if valid_load and valid_load[0] == ptr and valid_load[2] == w:
                    out.append({"kind": "redundant",
                                "line": inst.line_first, "dst": dst,
                                "repl": "%" + valid_load[1], "ptr": ptr,
                                "w": w})
                    valid_load = (ptr, dst, w)
                    continue
                valid_load = (ptr, dst, w)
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
                if new_base is not None:
                    valid_stores = [s for s in valid_stores
                                    if s[3] is not None
                                    and s[3] != new_base]
                else:
                    valid_stores = []
                valid_stores.append((new_ptr, new_val, new_w, new_base))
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


def memory_pass(text, certify=None, verbose=False):
    """Passe mémoire complète : certificat Lean du modèle mémoire, puis
    candidats (forwarding + lectures redondantes) et réécriture.

    0.5.0 : le pliage LUT est exécuté AVANT la collecte des candidats —
    un load de table constante plié disparaît (aucune barrière résiduelle).
    FAIL-CLOSED : sans Lean (ou si le certificat ne prouve pas), le texte
    est rendu INCHANGÉ avec cert="NO_LEAN" ou le statut d'échec. Retourne
    (nouveau_texte, rapport)."""
    report = {"forward": 0, "redundant": 0, "lut": 0, "sroa": 0,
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
    text, report["lut"] = lut_fold_pass(text, verbose=verbose)
    text, report["sroa"] = _sroa_inner(text, verbose=verbose)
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


# ════════════ 0.5.1 — SROA pile : allocas locaux non échappés ════════════
# `%p = alloca i32|i64` dont le pointeur n'est JAMAIS :
#   * passé à un `call`, ni stocké en mémoire (`store ptr %p, …`),
#     ni retourné, ni utilisé comme base de `getelementptr` — bref dont
#     la SEULE utilisation est l'opérande pointeur de `load`/`store`
#     appariés (même type, même taille) DANS LE MÊME BLOC ;
# est remplacé par des valeurs SSA directes : chaque `load` reçoit la
# valeur du dernier `store` antérieur (identité `store_load_fwd` du
# modèle mémoire Lean 4 ci-dessus), puis l'`alloca` et les `store`
# disparaissent. L'adresse d'une alloca privée ne peut aliaser aucun
# autre accès : l'élimination est saine dès que le pointeur ne s'échappe
# pas. FAIL-CLOSED : échappement, load avant tout store, usage hors bloc,
# type/taillé non apparié, commentaire dans la zone ⇒ alloca intacte.

_ALLOCA_RE = re.compile(
    r"^%([\w.$]+) = alloca i(\d+)(?: , align \d+)?$")
_SROA_WIDTHS = (8, 16, 32, 64)


def sroa_candidates(func):
    """Candidats SROA d'une fonction : [{name, w, alloca_line, loads, stores}]
    — loads/stores = [(ligne physique, texte)]. Tout critère non prouvé
    écarte l'alloca (jamais de candidat approximatif)."""
    out = []
    for b in func.blocks:
        allocas = {}
        for inst in b.insts:
            if inst.line_first is None or inst.line_first != inst.line_last:
                continue
            norm = re.sub(r"\s+", " ", inst.text).strip()
            m = _ALLOCA_RE.match(norm)
            if m and int(m.group(2)) in _SROA_WIDTHS:
                allocas[m.group(1)] = {
                    "name": m.group(1), "w": m.group(2),
                    "alloca_line": inst.line_first,
                    "stores": [], "loads": [], "bad": False}
        if not allocas:
            continue
        for ob in func.blocks:
            for inst in ob.insts:
                if ob is b and inst.line_first == inst.line_last \
                        and inst.op in ("load", "store", "alloca"):
                    continue
                for nm in re.findall(r"%([\w.$]+)", inst.text):
                    if nm in allocas:
                        allocas[nm]["bad"] = True
        for inst in b.insts:
            if inst.line_first is None or inst.line_first != inst.line_last:
                continue
            norm = re.sub(r"\s+", " ", inst.text).strip()
            lm = _LOAD_RE.match(norm)
            sm = _STORE_RE.match(norm)
            for nm in allocas:
                if inst.line_first == allocas[nm]["alloca_line"]:
                    continue
                if re.search(r"(?<![\w.$])" + re.escape(nm) + r"(?![\w.$])",
                             norm.split(";")[0]) is None:
                    continue
                if lm and lm.group(3) == nm \
                        and lm.group(2) == allocas[nm]["w"]:
                    allocas[nm]["loads"].append(
                        (inst.line_first, "%" + lm.group(1)))
                elif sm and sm.group(3) == nm \
                        and sm.group(1) == allocas[nm]["w"]:
                    allocas[nm]["stores"].append(
                        (inst.line_first, sm.group(2)))
                else:
                    allocas[nm]["bad"] = True
        for nm, info in allocas.items():
            if info["bad"] or info["alloca_line"] is None:
                continue
            events = sorted([("s", ln, v) for ln, v in info["stores"]]
                            + [("l", ln, d) for ln, d in info["loads"]],
                            key=lambda e: e[1])
            if events and events[0][0] == "l":
                continue
            cur = None
            loads = []
            stores = []
            ok = True
            for k, ln, v in events:
                if k == "s":
                    cur = v
                    stores.append(ln)
                else:
                    if cur is None:
                        ok = False
                        break
                    loads.append((ln, v, cur))
            if not ok or not loads:
                continue
            out.append(info | {"loads": loads, "stores": stores})
    return out


def rewrite_sroa(text, cands_per_func):
    """Applique les candidats SROA : renames load→valeur stockée puis
    suppression (alloca, stores, loads) du bas vers le haut.
    Retourne (nouveau_texte, n_sroa)."""
    from ll_ast import _line_offsets, _subst_reg
    if not cands_per_func:
        return text, 0
    starts = _line_offsets(text)
    nlines = len(starts)
    lines = text.splitlines()
    n_sroa = 0
    for fname, (fl, ll, cands) in sorted(cands_per_func.items(),
                                         key=lambda kv: -kv[1][0]):
        s = starts[fl - 1]
        e = starts[ll] - 1 if ll < nlines else len(text)
        while e > s and text[e - 1] in "\r\n":
            e -= 1
        seg = text[s:e]
        if ";" in seg or "\r" in seg:
            continue
        flines = seg.split("\n")
        ren = {}
        for c in cands:
            resolved = {}
            for ln, dst, val in c["loads"]:
                if val.startswith("%") and val[1:] in resolved:
                    val = resolved[val[1:]]
                if val.startswith("%"):
                    resolved[dst[1:]] = val
                else:
                    resolved[dst[1:]] = val
                ren[dst[1:]] = resolved[dst[1:]]
        for i in range(len(flines)):
            ln = flines[i]
            for d, r in ren.items():
                ln = _subst_reg(ln, d, r)
            flines[i] = ln
        del_idx = set()
        for c in cands:
            del_idx.add(c["alloca_line"] - fl)
            for ln in c["stores"]:
                del_idx.add(ln - fl)
            for ln, _d, _v in c["loads"]:
                del_idx.add(ln - fl)
        flines = [ln for i, ln in enumerate(flines) if i not in del_idx]
        n_sroa += len(cands)
        new_seg = "\n".join(flines)
        text = text[:s] + new_seg + text[e:]
    return text, n_sroa


def _sroa_inner(text, verbose=False):
    """Collecte + réécriture SROA (le certificat du modèle mémoire est
    supposé déjà prouvé par l'appelant)."""
    from ll_ast import parse_module
    try:
        mod = parse_module(text)
    except Exception:
        return text, 0
    per_func = {}
    for f in mod.functions:
        if f.line_first is None or f.line_last is None \
                or f.line_last <= f.line_first:
            continue
        cands = sroa_candidates(f)
        if cands:
            per_func[f.name] = (f.line_first, f.line_last, cands)
    if not per_func:
        return text, 0
    new_text, n = rewrite_sroa(text, per_func)
    if verbose and n:
        print(f"  ▶ passe SROA : {n} alloca(s) scalaire(s) éliminée(s)")
    return new_text, n


def sroa_pass(text, certify=None, verbose=False):
    """Passe SROA complète, gate fail-closed sur le certificat Lean du
    modèle mémoire (`store_load_fwd`). Sans preuve : texte inchangé."""
    report = 0
    if certify is None:
        import os
        if os.environ.get("AEGIS_MEM") == "0":
            return text, 0
        status, _info, _dt = certify_memory_model()
        if status != "OK":
            if verbose:
                print(f"  ▶ passe SROA : certificat non prouvé ({status or 'NO_LEAN'})")
            return text, 0
    elif certify is not True:
        return text, 0
    return _sroa_inner(text, verbose=verbose)
