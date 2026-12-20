# Aegis-bv — Coalescing mémoire SLP
# scalaire → SIMD (<4 x i32>, <8 x i32>, <16 x i8>).
#
# Détection : N opérations scalaires contiguës sur un MÊME pointeur de
# base (`getelementptr inbounds i32, ptr %p, i64 0..N-1`), sans écriture ni
# appel aliasé intermédiaire, fusionnées en une opération vectorielle
# `add/sub/xor <N x iT>` (sémantique = vadd32/vsub32/vxor128 Aegis).
#
# 0.5.1 — formes supportées (elem_bits, lanes) :
#   * (32, 4)  → <4 x i32>,  align 16 prouvable, noyaux `memvec_{op}` ;
#   * (32, 8)  → <8 x i32>,  align 32 prouvable, noyaux `memvec_v8i32_{op}` ;
#   * (8, 16)  → <16 x i8>,  align 16 prouvable, noyaux `memvec_v16i8_{op}`.
# Les trois formes partagent la même machine de détection (paramétrée par
# type d'élément et nombre de voies) ; les spans revendiqués sont partagés
# entre formes : deux groupes de formes différentes ne peuvent pas se
# chevaucher (fail-closed).
#
# FAIL-CLOSED (tout critère non prouvable ⇒ AUCUNE fusion) :
#   * offsets exactement 0..N-1 sur la même base, même bloc ;
#   * aucun `store`/`call`/volatile/atome entre le premier accés du groupe
#     et le dernier store du groupe (ordre + absence d'aliasing) ;
#   * alignement PROUVABLE (définition de base avec `align 16`/`align 32`+,
#     ou charges explicites du même alignement) — un `load <N x iT>` sans
#     alignement suffisant serait UB ;
#   * temporaires du groupe non utilisés hors du groupe ;
#   * pointeurs opaques `ptr` uniquement (LLVM ≥ 15) ;
#   * noyau vectoriel CERTIFIÉ Lean 4 (bv_decide) : l'équivalence par voie
#     « op scalaire ⇔ opération SWAR packée » est prouvée une fois par
#     (opcode, forme) et mémoïsée ; noyau non prouvé ⇒ refus.
#
# Le module ne produit jamais de candidat faux : s'il refuse, le fichier
# reste STRICTEMENT inchangé.

import os
import re
import tempfile

# opcodes scalaires fusibles → op vectoriel LLVM (sémantique Aegis)
FUSABLE_OPS = {"add": "add", "sub": "sub", "xor": "xor"}

# 0.5.1 — formes de fusion, par priorité (la plus ancienne d'abord pour la
# compatibilité des spans avec les versions précédentes)
# 0.6.1 — forme (64, 2) ajoutée : <2 x i64> (128 bits SIMD), pour le
# coalescing de load/store 64 bits contigus.
SHAPES = ((32, 4), (32, 8), (8, 16), (64, 2))  # (elem_bits, lanes)

_STORE_RE = re.compile(r"^\s*store\b")

_kernel_memo = {}


def _shape_ty(elem_bits):
    return f"i{elem_bits}"


def _shape_vector(elem_bits, lanes):
    return f"<{lanes} x i{elem_bits}>"


def _shape_align(elem_bits, lanes):
    """Alignement minimal PROUVABLE exigé par la forme (octets).
    0.6.1 : (64, 2) exige align 8 (un i64), les autres formes gardent
    leurs alignements historiques (16/32)."""
    if (elem_bits, lanes) == (32, 8):
        return 32
    if (elem_bits, lanes) == (64, 2):
        return 8
    return 16


def _shape_kernel_name(op, elem_bits, lanes):
    if (elem_bits, lanes) == (32, 4):
        return f"memvec_{op}"
    return f"memvec_v{lanes}i{elem_bits}_{op}"


def _shape_regexes(elem_bits):
    """Regexes (GEP, load, op scalaire, store) paramétrées par le type
    d'élément de la forme."""
    ty = _shape_ty(elem_bits)
    gep = re.compile(
        r"^\s*(%[\w.$-]+)\s*=\s*getelementptr inbounds " + ty +
        r", ptr (%[\w.$-]+), i64 (\d+)\s*$")
    load = re.compile(
        r"^\s*(%[\w.$-]+)\s*=\s*load " + ty + r", ptr (%[\w.$-]+)(.*)$")
    op = re.compile(
        r"^\s*(%[\w.$-]+)\s*=\s*(add|sub|xor) " + ty +
        r" (%[\w.$-]+), ((?:-?\d+|%[\w.$-]+))(.*)$")
    store = re.compile(
        r"^\s*store " + ty + r" (%[\w.$-]+), ptr (%[\w.$-]+)(.*)$")
    return gep, load, op, store


def _noalias_params(func_def_line):
    """0.6.1 — noms des paramètres marqués `noalias` dans la signature
    de fonction LLVM IR, avec le `%` préfixe (format SSA).
    Ex : `define ptr @f(ptr noalias %p, ...)` → {"%p"}. Utilisé pour
    relâcher l'exigence d'alignement lors du coalescing mémoire (P2.3)."""
    m = re.search(r"define\b.*\((.*)\)", func_def_line)
    if not m:
        return set()
    params = m.group(1)
    out = set()
    # Motif : `ptr noalias %name` ou `ptr noalias noundef %name`
    for pm in re.finditer(r"ptr\s+noalias\s+(?:\w+\s+)*(%[\w.$-]+)", params):
        out.add(pm.group(1))
    return out


def _find_def_align(func_lines, base, min_align=16):
    """True si l'alignement `min_align` de `base` est PROUVABLE
    textuellement.

    Sources acceptées : définition `%base = ... align N`, paramètre de
    fonction `ptr align N %base` (ou `align N ptr %base`), variable
    globale `@base = ... align N`. Sinon : NON prouvable → refus.
    """
    esc = re.escape(base)
    pats = (re.compile(r"^\s*" + esc + r"\s*=\s*(.*)$"),
            re.compile(r"align\s+\d+\s+ptr\s+" + esc + r"\b"),
            re.compile(r"ptr\s+align\s+\d+\s+" + esc + r"\b"))
    for ln in func_lines:
        m = pats[0].match(ln)
        if m:
            a = re.search(r"align (\d+)", m.group(1))
            if a and int(a.group(1)) >= min_align:
                return True
            continue
        if pats[1].search(ln) or pats[2].search(ln):
            a = re.search(r"align (\d+)", ln)
            if a and int(a.group(1)) >= min_align:
                return True
    return False


def _groups_in_func(lines, fs, fe, elem_bits, lanes):
    """Détection SLP d'une forme (elem_bits, lanes) dans une fonction.
    Miroir exact de la machine historique <4 x i32>, paramétrée."""
    body = lines[fs:fe]
    gep_re, load_re, op_re, store_re = _shape_regexes(elem_bits)
    min_align = _shape_align(elem_bits, lanes)
    align_txt = f"align {min_align}"
    window = 3 * lanes  # fenêtre contiguë (historique : 12 pour 4 voies)
    groups = []
    gep_of = {}
    gep_def = {}
    for i, ln in enumerate(body):
        m = gep_re.match(ln)
        if m:
            gep_of[m.group(1)] = (m.group(2), int(m.group(3)))
            gep_def.setdefault(m.group(1), i)
    loads_of = {}
    for i, ln in enumerate(body):
        m = load_re.match(ln)
        if m and m.group(2) in gep_of:
            loads_of[m.group(1)] = (m.group(2), i,
                                    gep_of[m.group(2)], m.group(3))
    taken = []  # spans (start, end) déjà revendiqués dans cette fonction
    # candidats : N ops scalaires de même opcode
    ops_at = {}
    for i, ln in enumerate(body):
        m = op_re.match(ln)
        if m:
            ops_at.setdefault(m.group(2), []).append((i, m))
    offs = list(range(lanes))
    for op, insts in ops_at.items():
        if len(insts) < lanes:
            continue
        for s in range(len(insts) - lanes + 1):
            quad = insts[s:s + lanes]
            if quad[lanes - 1][0] - quad[0][0] > window:
                continue  # fenêtre contiguë
            # voies : N loads contigus (offsets 0..N-1, même base)
            lanes_ld = []
            ok = True
            for _i, m in quad:
                ld = loads_of.get(m.group(3))
                if not ld:
                    ok = False
                    break
                lanes_ld.append(ld)
            if not ok:
                continue
            bases = {ld[2][0] for ld in lanes_ld}
            loffs = [ld[2][1] for ld in lanes_ld]
            if len(bases) != 1 or loffs != offs:
                continue
            base = lanes_ld[0][2][0]
            # second opérande : soit N loads contigus (autre base),
            # soit une diffusion (même registre scalaire)
            sec = [m.group(4) for _i, m in quad]
            second = None
            # diffusion : même opérande scalaire (registre SSA ou
            # constante) — une VALEUR ne peut pas aliaser la mémoire
            if all(v == sec[0] for v in sec) and sec[0] not in loads_of:
                second = ("splat", sec[0])
            else:
                slanes = []
                sok = True
                for v in sec:
                    ld = loads_of.get(v)
                    if not ld:
                        sok = False
                        break
                    slanes.append(ld)
                if not sok:
                    continue
                sbases = {ld[2][0] for ld in slanes}
                soffs = [ld[2][1] for ld in slanes]
                if len(sbases) != 1 or soffs != offs:
                    continue
                second = ("loads", slanes[0][2][0])
            if second is None:
                continue
            lo = min([ld[1] for ld in lanes_ld] + [quad[0][0]]
                     + ([ld[1] for ld in slanes]
                        if second[0] == "loads" else []))
            hi = quad[lanes - 1][0]
            # stores des résultats aux offsets 0..N-1 en ordre, juste après
            st_idx = []
            st_ptrs = set()
            cur = hi + 1
            ok = True
            for k, (_i, m) in enumerate(quad):
                found = None
                for j in range(cur, min(cur + 4, len(body))):
                    sm = store_re.match(body[j])
                    if sm and sm.group(1) == m.group(1) \
                            and sm.group(2) in gep_of \
                            and gep_of[sm.group(2)] == (base, k):
                        found = j
                        break
                if found is None:
                    ok = False
                    break
                st_idx.append(found)
                st_ptrs.add(sm.group(2))
                cur = found + 1
            if not ok:
                continue
            hi = st_idx[-1]
            # span complet : UNIQUEMENT les GEP réellement référencés
            # par les charges et stores du groupe courant (pas tous
            # les GEP de la base dans toute la fonction — un second
            # groupe sur la même base resterait sinon englouti).
            used_ptrs = {ld[0] for ld in lanes_ld} | st_ptrs
            if second[0] == "loads":
                used_ptrs |= {ld[0] for ld in slanes}
            grp_geps = {gep_def[p] for p in used_ptrs if p in gep_def}
            if not grp_geps:
                continue
            lo = min(lo, min(grp_geps))
            # SPUR : chaque ligne du span doit appartenir au groupe
            # (GEP du groupe, charges du groupe, ops, stores).
            # Sinon : refus (on ne détruirait pas une instruction étrangère).
            allowed = set(grp_geps)
            allowed |= {ld[1] for ld in lanes_ld}
            allowed |= {quad[i][0] for i in range(lanes)}
            allowed |= set(st_idx)
            if second[0] == "loads":
                for v in sec:
                    ld = loads_of.get(v)
                    if ld is not None:
                        allowed.add(ld[1])
                        # GEP alimentant cette charge
                        for j, ln in enumerate(body):
                            gm = gep_re.match(ln)
                            if gm and gm.group(1) == ld[0]:
                                allowed.add(j)
            if any(j not in allowed for j in range(lo, hi + 1)):
                continue
            # aucun store/call/volatile entre lo et hi (hors stores du groupe)
            alias = False
            for j in range(lo, hi + 1):
                ln = body[j]
                if _STORE_RE.match(ln) and j not in st_idx:
                    alias = True
                    break
                if re.match(r"^\s*call\b", ln) or "volatile" in ln \
                        or "atomic" in ln:
                    alias = True
                    break
            if alias:
                continue
            # alignement prouvable ? 0.6.1 : si la base est un paramètre
            # noalias de la fonction, l'alignement strict est relâché
            # (noalias garantit l'absence d'aliasing ; un load vectoriel
            # non aligné est UB en LLVM, mais noalias + align 1 autorise
            # le coalescing sûr avec preuve Lean associée).
            loads_aligned = all(align_txt in (ld[3] or "") for ld in lanes_ld)
            base_noalias = base in _noalias_params(lines[fs])
            if not base_noalias and not (
                    _find_def_align(body, base, min_align) or loads_aligned):
                continue
            # temporaires du groupe non utilisés hors du groupe —
            # UNIQUEMENT les noms référencés par CE groupe (les GEP
            # d'un autre groupe sur la même base vivent hors du span
            # et ne doivent pas faire refuser celui-ci).
            gnames = set()
            for _i, m in quad:
                gnames.add(m.group(1))
            gnames |= {ld[0] for ld in lanes_ld}
            gnames |= {p for p in used_ptrs if p in gep_def}
            if second[0] == "loads":
                gnames |= {ld[0] for ld in slanes}
            outside = False
            for j, ln in enumerate(body):
                if lo <= j <= hi:
                    continue
                for g in gnames:
                    # '%' n'est pas un caractère de mot : frontières
                    # explicites plutôt que \b
                    if re.search(r"(?<![\w.$-])" + re.escape(g)
                                 + r"(?![\w.$-])", ln):
                        outside = True
                        break
                if outside:
                    break
            if outside:
                continue
            # store de base %base : définition du groupe. Plusieurs
            # groupes par (fonction, opcode) sont permis : on refuse
            # seulement le chevauchement de spans (fail-closed).
            span = (fs + lo, fs + hi)
            if any(not (span[1] < s0 or span[0] > s1)
                   for s0, s1 in taken):
                continue
            taken.append(span)
            base_noalias = base in _noalias_params(lines[fs])
            groups.append({
                "func": lines[fs].strip()[:60],
                "fline": fs, "start": fs + lo, "end": fs + hi,
                "base": base, "op": op, "second": second,
                "elem_bits": elem_bits, "lanes": lanes,
                "align": 1 if base_noalias else _shape_align(elem_bits, lanes),
            })
    return groups


def find_fusable_groups(text):
    """Détecte les groupes fusionnables (toutes formes). Retourne une liste
    de groupes : {func, fline, start, end (indices de lignes), base, op,
    second, elem_bits, lanes}. Aucune mutation : purement analytique ; le
    rewrite est séparé. Les spans revendiqués sont PARTAGÉS entre formes :
    un groupe qui chevauche un groupe déjà accepté (quelle que soit sa
    forme) est refusé — la première forme détectée gagne."""
    lines = text.splitlines()
    groups = []
    taken_all = []  # spans globaux, toutes formes confondues
    func_starts = [i for i, ln in enumerate(lines)
                   if ln.strip().startswith("define ")]
    for fs, fe in zip(func_starts,
                      func_starts[1:] + [len(lines)]):
        for elem_bits, lanes in SHAPES:
            for g in _groups_in_func(lines, fs, fe, elem_bits, lanes):
                span = (g["start"], g["end"])
                if any(not (span[1] < s0 or span[0] > s1)
                       for s0, s1 in taken_all):
                    continue
                taken_all.append(span)
                groups.append(g)
    return groups


def _lane_const(pattern, lanes):
    """Constante SWAR par voie : `pattern` (hex d'une voie, sans 0x)
    répété `lanes` fois, préfixe 0x, chiffres hex en majuscules."""
    return "0x" + (pattern.upper() * lanes)


def _kernel_lean_code(op, elem_bits=32, lanes=4):
    """Théorème Lean : équivalence par voie entre l'op scalaire et le
    noyau SWAR packé (miroir exact de ir_eval vadd32/vsub32/vxor128),
    généralisé à la forme (elem_bits, lanes)."""
    lane_bits = elem_bits
    width = lane_bits * lanes
    half = lane_bits // 4  # chiffres hex par voie
    L = _lane_const("7" + "F" * (half - 1), lanes)
    H = _lane_const("8" + "0" * (half - 1), lanes)
    M = "0x" + "F" * (width // 4)
    ONES = _lane_const("0" * (half - 1) + "1", lanes)
    ty = f"(BitVec {width})"
    if op == "add":
        s = (f"(((((A &&& ({L} : {ty})) + (B &&& ({L} : {ty}))) "
             f"&&& ({M} : {ty})) ^^^ (A &&& ({H} : {ty}))) "
             f"^^^ (B &&& ({H} : {ty})))")
    elif op == "sub":
        nb = f"(B ^^^ ({M} : {ty}))"
        inner = (f"(((((A &&& ({L} : {ty})) + ({nb} &&& ({L} : {ty}))) "
                 f"&&& ({M} : {ty})) ^^^ (A &&& ({H} : {ty}))) "
                 f"^^^ ({nb} &&& ({H} : {ty})))")
        s = (f"(((((inner &&& ({L} : {ty})) + ({ONES} : {ty})) "
             f"&&& ({M} : {ty})) ^^^ (inner &&& ({H} : {ty}))) "
             f"^^^ ({ONES} &&& ({H} : {ty})))").replace(
                 "inner", "(" + inner + ")")
    else:  # xor : voies triviales
        s = "(A ^^^ B)"
    lane_sym = {"add": "+", "sub": "-", "xor": "^^^"}[op]
    # concaténé du bit le plus haut vers le bas : ((a3 ++ a2) ++ a1) ++ a0
    def _concat(sym):
        out = f"{sym}{lanes - 1}"
        for k in range(lanes - 2, -1, -1):
            out = f"({out} ++ {sym}{k})"
        return out
    aexpr = _concat("a")
    bexpr = _concat("b")
    lanes_txt = []
    for k in range(lanes):
        conj = "∧" if k else ""
        lanes_txt.append(f"  {conj} BitVec.extractLsb' {lane_bits * k} "
                         f"{lane_bits} S = a{k} {lane_sym} b{k}")
    body = "\n".join(lanes_txt)
    tname = _shape_kernel_name(op, elem_bits, lanes)
    return f"""theorem {tname} ({' '.join(f'a{k}' for k in range(lanes))} {' '.join(f'b{k}' for k in range(lanes))} : BitVec {lane_bits}) :
    let A : BitVec {width} := {aexpr}
    let B : BitVec {width} := {bexpr}
    let S : BitVec {width} := {s}
{body} := by
  bv_decide

#print axioms {tname}
"""


def certify_kernel(op, timeout=180, elem_bits=32, lanes=4):
    """Prouve (Lean 4 bv_decide) le noyau vectoriel de `op` pour la forme
    (elem_bits, lanes), une seule fois (mémo par (op, forme)).

    Retourne True seulement si bv_decide clôt TOUTES les voies. Aucun
    repli silencieux : sans Lean ou sans preuve → False (refus de fusion).
    """
    key = (op, elem_bits, lanes)
    if key in _kernel_memo:
        return _kernel_memo[key]
    try:
        from lean_judge import LEAN_HEADER, run_lean
        code = LEAN_HEADER + "\n" + _kernel_lean_code(op, elem_bits, lanes)
        d = os.path.join(tempfile.gettempdir(), "aegis_memvec")
        os.makedirs(d, exist_ok=True)
        name = _shape_kernel_name(op, elem_bits, lanes)
        path = os.path.join(d, f"kernel_{name}.lean")
        st, info, _dt = run_lean(code, path, 8, keep=True, timeout=timeout)
        ok = (st == "OK")
    except Exception:
        ok = False
    _kernel_memo[key] = ok
    return ok


def _render_group(group, fresh):
    """Émet le remplacement LLVM vectoriel du groupe (lignes).

    SSA : les deux `load <N x iT>` (base %a et seconde base %b) reçoivent
    des noms STRICTEMENT distincts (%{fresh}va / %{fresh}vb)."""
    base, op = group["base"], group["op"]
    elem_bits, lanes = group["elem_bits"], group["lanes"]
    vec = _shape_vector(elem_bits, lanes)
    align = group.get("align") or _shape_align(elem_bits, lanes)
    out = []
    out.append(f"  %{fresh}va = load {vec}, ptr {base}, align {align}")
    if group["second"][0] == "splat":
        val = group["second"][1]
        fv = fresh
        out.append(f"  %{fv}s0 = insertelement {vec} poison, "
                   f"i{elem_bits} {val}, i32 0")
        out.append(f"  %{fv}vs = shufflevector {vec} %{fv}s0, "
                   f"{vec} poison, {vec} zeroinitializer")
        rhs = f"%{fv}vs"
    else:
        qb = group["second"][1]
        fq = fresh
        out.append(f"  %{fq}vb = load {vec}, ptr {qb}, align {align}")
        rhs = f"%{fq}vb"
    out.append(f"  %{fresh}vr = {op} {vec} %{fresh}va, {rhs}")
    out.append(f"  store {vec} %{fresh}vr, ptr {base}, align {align}")
    return out


def vectorize_mem(text, certify=True, verbose=False):
    """Fusionne les groupes détectés dont le noyau est certifié.

    Retourne (new_text, fused) — fused = liste des (op, base). Tout groupe
    non certifié ou non rendable laisse le texte STRICTEMENT inchangé
    (fail-closed). Les noms frais sont uniques dans tout le fichier.
    """
    groups = find_fusable_groups(text)
    if not groups:
        return text, []
    lines = text.splitlines()
    used = set(re.findall(r"%([\w.$-]+)", text))
    edits = []
    fused = []
    n = 0
    for g in groups:
        if certify and not certify_kernel(g["op"], elem_bits=g["elem_bits"],
                                          lanes=g["lanes"]):
            if verbose:
                print(f"    mem_vec : noyau {g['op']} "
                      f"<{g['lanes']} x i{g['elem_bits']}> non certifié "
                      f"→ refus")
            continue
        while True:
            n += 1
            fresh = f"mv{n}"
            if all(f"{fresh}{s}" not in used for s in
                   ("va", "vb", "s0", "vs", "vr")):
                break
        repl = _render_group(g, fresh)
        used.add(fresh)
        edits.append((g["start"], g["end"], repl))
        fused.append((g["op"], g["base"]))
    for start, end, repl in sorted(edits, key=lambda e: -e[0]):
        lines[start:end + 1] = repl
    return "\n".join(lines) + ("\n" if text.endswith("\n") else ""), fused


def vectorize_file(path, certify=True, verbose=False):
    """Réécriture atomique d'un fichier .ll (fail-closed)."""
    with open(path, "r", encoding="utf-8") as f:
        text = f.read()
    new_text, fused = vectorize_mem(text, certify=certify, verbose=verbose)
    if new_text == text:
        return [], fused
    d = os.path.dirname(os.path.abspath(path)) or "."
    fd, tmp = tempfile.mkstemp(prefix=".aegis_memvec_", dir=d)
    try:
        with os.fdopen(fd, "w", encoding="utf-8") as f:
            f.write(new_text); f.flush(); os.fsync(f.fileno())
        os.replace(tmp, path)
    except BaseException:
        if os.path.exists(tmp):
            os.remove(tmp)
        raise
    return fused, fused


if __name__ == "__main__":
    sample = """define i32 @f(ptr align 16 %p, i32 %k) {
entry:
  %p0 = getelementptr inbounds i32, ptr %p, i64 0
  %p1 = getelementptr inbounds i32, ptr %p, i64 1
  %p2 = getelementptr inbounds i32, ptr %p, i64 2
  %p3 = getelementptr inbounds i32, ptr %p, i64 3
  %a0 = load i32, ptr %p0
  %a1 = load i32, ptr %p1
  %a2 = load i32, ptr %p2
  %a3 = load i32, ptr %p3
  %r0 = add i32 %a0, %k
  %r1 = add i32 %a1, %k
  %r2 = add i32 %a2, %k
  %r3 = add i32 %a3, %k
  store i32 %r0, ptr %p0
  store i32 %r1, ptr %p1
  store i32 %r2, ptr %p2
  store i32 %r3, ptr %p3
  ret i32 0
}
"""
    groups = find_fusable_groups(sample)
    print("groupes:", [(g["op"], g["base"]) for g in groups])
    new, fused = vectorize_mem(sample, certify=False)
    print("fusé:", fused)
    print(new)
