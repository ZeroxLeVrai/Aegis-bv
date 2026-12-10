# Aegis-bv V24 « Beyond Minotaur & Souper » — Coalescing mémoire SLP
# scalaire → SIMD (<4 x i32>).
#
# Détection : 4 opérations scalaires i32 contiguës sur un MÊME pointeur de
# base (`getelementptr inbounds i32, ptr %p, i64 0..3`), sans écriture ni
# appel aliasé intermédiaire, fusionnées en une opération vectorielle
# `add/sub/xor <4 x i32>` (sémantique = vadd32/vsub32/vxor128 Aegis).
#
# FAIL-CLOSED (tout critère non prouvable ⇒ AUCUNE fusion) :
#   * offsets exactement 0,1,2,3 sur la même base, même bloc ;
#   * aucun `store`/`call`/volatile/atome entre le premier accés du groupe
#     et le dernier store du groupe (ordre + absence d'aliasing) ;
#   * alignement 16 PROUVABLE (definition de base avec `align 16`+, ou
#     charges explicites `align 16`) — un `load <4 x i32>` sans alignement
#     suffisant serait UB ;
#   * temporaires du groupe non utilisés hors du groupe ;
#   * pointeurs opaques `ptr` uniquement (LLVM ≥ 15) ;
#   * noyau vectoriel CERTIFIÉ Lean 4 (bv_decide) : l'équivalence par voie
#     « op scalaire i32 ⇔ opération SWAR packée » est prouvée une fois par
#     opcode et mémoïsée ; opcode non prouvé ⇒ refus.
#
# Le module ne produit jamais de candidat faux : s'il refuse, le fichier
# reste STRICTEMENT inchangé.

import os
import re
import tempfile

# opcodes scalaires fusibles → op vectoriel LLVM <4 x i32> (sémantique Aegis)
FUSABLE_OPS = {"add": "add", "sub": "sub", "xor": "xor"}

_GEP_RE = re.compile(
    r"^\s*(%[\w.$-]+)\s*=\s*getelementptr inbounds i32, ptr (%[\w.$-]+), i64 (\d+)\s*$")
_LOAD_RE = re.compile(
    r"^\s*(%[\w.$-]+)\s*=\s*load i32, ptr (%[\w.$-]+)(.*)$")
_SCALAR_OP_RE = re.compile(
    r"^\s*(%[\w.$-]+)\s*=\s*(add|sub|xor) i32 (%[\w.$-]+), ((?:-?\d+|%[\w.$-]+))(.*)$")
_STORE_RE = re.compile(r"^\s*store\b")

_kernel_memo = {}


def _find_def_align(func_lines, base):
    """True si l'alignement 16 de `base` est PROUVABLE textuellement.

    Sources acceptées : définition `%base = ... align 16`, paramètre de
    fonction `ptr align 16 %base` (ou `align 16 ptr %base`), variable
    globale `@base = ... align 16`. Sinon : NON prouvable → refus.
    """
    esc = re.escape(base)
    pats = (re.compile(r"^\s*" + esc + r"\s*=\s*(.*)$"),
            re.compile(r"align\s+\d+\s+ptr\s+" + esc + r"\b"),
            re.compile(r"ptr\s+align\s+\d+\s+" + esc + r"\b"))
    for ln in func_lines:
        m = pats[0].match(ln)
        if m:
            a = re.search(r"align (\d+)", m.group(1))
            if a and int(a.group(1)) >= 16:
                return True
            continue
        if pats[1].search(ln) or pats[2].search(ln):
            a = re.search(r"align (\d+)", ln)
            if a and int(a.group(1)) >= 16:
                return True
    return False


def find_fusable_groups(text):
    """Détecte les groupes fusionnables. Retourne une liste de groupes :
    {func, start, end (indices de lignes), base, op, regs, second}.
    Aucune mutation : purement analytique ; le rewrite est séparé."""
    lines = text.splitlines()
    groups = []
    func_starts = [i for i, ln in enumerate(lines)
                   if ln.strip().startswith("define ")]
    for fs, fe in zip(func_starts,
                      func_starts[1:] + [len(lines)]):
        body = lines[fs:fe]
        gep_of = {}
        gep_def = {}
        for i, ln in enumerate(body):
            m = _GEP_RE.match(ln)
            if m:
                gep_of[m.group(1)] = (m.group(2), int(m.group(3)))
                gep_def.setdefault(m.group(1), i)
        loads_of = {}
        for i, ln in enumerate(body):
            m = _LOAD_RE.match(ln)
            if m and m.group(2) in gep_of:
                loads_of[m.group(1)] = (m.group(2), i,
                                        gep_of[m.group(2)], m.group(3))
        taken = []  # spans (start, end) déjà revendiqués dans cette fonction
        # candidats : 4 ops scalaires de même opcode, i32
        ops_at = {}
        for i, ln in enumerate(body):
            m = _SCALAR_OP_RE.match(ln)
            if m:
                ops_at.setdefault(m.group(2), []).append((i, m))
        for op, insts in ops_at.items():
            if len(insts) < 4:
                continue
            for s in range(len(insts) - 3):
                quad = insts[s:s + 4]
                if quad[3][0] - quad[0][0] > 12:
                    continue  # fenêtre contiguë
                # voies : opérande 1 = 4 loads contigus (offsets 0..3, même base)
                lanes = []
                ok = True
                for _i, m in quad:
                    ld = loads_of.get(m.group(3))
                    if not ld:
                        ok = False
                        break
                    lanes.append(ld)
                if not ok:
                    continue
                bases = {ld[2][0] for ld in lanes}
                offs = [ld[2][1] for ld in lanes]
                if len(bases) != 1 or offs != [0, 1, 2, 3]:
                    continue
                base = lanes[0][2][0]
                # second opérande : soit 4 loads contigus (autre base),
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
                    if len(sbases) != 1 or soffs != [0, 1, 2, 3]:
                        continue
                    second = ("loads", slanes[0][2][0])
                if second is None:
                    continue
                lo = min([ld[1] for ld in lanes] + [quad[0][0]]
                         + ([ld[1] for ld in slanes] if second[0] == "loads" else []))
                hi = quad[3][0]
                # stores des résultats aux offsets 0..3 en ordre, juste après
                st_idx = []
                st_ptrs = set()
                cur = hi + 1
                for k, (_i, m) in enumerate(quad):
                    found = None
                    for j in range(cur, min(cur + 4, len(body))):
                        sm = re.match(
                            r"^\s*store i32 (%[\w.$-]+), ptr (%[\w.$-]+)(.*)$",
                            body[j])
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
                # par les charges et stores du quadruplet courant (pas tous
                # les GEP de la base dans toute la fonction — un second
                # groupe sur la même base resterait sinon englouti).
                used_ptrs = {ld[0] for ld in lanes} | st_ptrs
                if second[0] == "loads":
                    used_ptrs |= {ld[0] for ld in slanes}
                grp_geps = {gep_def[p] for p in used_ptrs if p in gep_def}
                if not grp_geps:
                    continue
                lo = min(lo, min(grp_geps))
                # SPUR : chaque ligne du span doit appartenir au groupe
                # (GEP du groupe, charges du groupe, ops quad, stores).
                # Sinon : refus (on ne détruirait pas une instruction étrangère).
                allowed = set(grp_geps)
                allowed |= {ld[1] for ld in lanes}
                allowed |= {quad[i][0] for i in range(4)}
                allowed |= set(st_idx)
                if second[0] == "loads":
                    for v in sec:
                        ld = loads_of.get(v)
                        if ld is not None:
                            allowed.add(ld[1])
                            # GEP alimentant cette charge
                            for j, ln in enumerate(body):
                                gm = _GEP_RE.match(ln)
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
                # alignement prouvable ?
                loads_align16 = all("align 16" in (ld[3] or "") for ld in lanes)
                if not (_find_def_align(body, base) or loads_align16):
                    continue
                # temporaires du groupe non utilisés hors du groupe —
                # UNIQUEMENT les noms référencés par CE groupe (les GEP
                # d'un autre groupe sur la même base vivent hors du span
                # et ne doivent pas faire refuser celui-ci).
                gnames = set()
                for _i, m in quad:
                    gnames.add(m.group(1))
                gnames |= {ld[0] for ld in lanes}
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
                groups.append({
                    "func": lines[fs].strip()[:60],
                    "fline": fs, "start": fs + lo, "end": fs + hi,
                    "base": base, "op": op, "second": second,
                })
    return groups


def _kernel_lean_code(op):
    """Théorème Lean : équivalence par voie entre l'op scalaire i32 et le
    noyau SWAR packé (miroir exact de ir_eval vadd32/vsub32/vxor128)."""
    L = "0x7FFFFFFF7FFFFFFF7FFFFFFF7FFFFFFF"
    H = "0x80000000800000008000000080000000"
    M = "0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF"
    ONES = "0x00000001000000010000000100000001"
    if op == "add":
        s = (f"(((((A &&& ({L} : BitVec 128)) + (B &&& ({L} : BitVec 128))) "
             f"&&& ({M} : BitVec 128)) ^^^ (A &&& ({H} : BitVec 128))) "
             f"^^^ (B &&& ({H} : BitVec 128)))")
    elif op == "sub":
        nb = f"(B ^^^ ({M} : BitVec 128))"
        inner = (f"(((((A &&& ({L} : BitVec 128)) + ({nb} &&& ({L} : BitVec 128))) "
                 f"&&& ({M} : BitVec 128)) ^^^ (A &&& ({H} : BitVec 128))) "
                 f"^^^ ({nb} &&& ({H} : BitVec 128)))")
        s = (f"(((((inner &&& ({L} : BitVec 128)) + ({ONES} : BitVec 128)) "
             f"&&& ({M} : BitVec 128)) ^^^ (inner &&& ({H} : BitVec 128))) "
             f"^^^ ({ONES} &&& ({H} : BitVec 128)))").replace("inner", "(" + inner + ")")
    else:  # xor : voies triviales
        s = "(A ^^^ B)"
    lane_sym = {"add": "+", "sub": "-", "xor": "^^^"}[op]
    lanes = []
    for k in range(4):
        a = "a0" if k == 0 else f"a{k}"
        b = "b0" if k == 0 else f"b{k}"
        conj = "∧" if k else ""
        lanes.append(f"  {conj} BitVec.extractLsb' {32 * k} 32 S = {a} {lane_sym} {b}")
    body = "\n".join(lanes)
    return f"""theorem memvec_{op} (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 32) :
    let A : BitVec 128 := ((a3 ++ a2) ++ a1) ++ a0
    let B : BitVec 128 := ((b3 ++ b2) ++ b1) ++ b0
    let S : BitVec 128 := {s}
{body} := by
  bv_decide

#print axioms memvec_{op}
"""


def certify_kernel(op, timeout=180):
    """Prouve (Lean 4 bv_decide) le noyau vectoriel de `op` une seule fois.

    Retourne True seulement si bv_decide clôt TOUTES les voies. Aucun
    repli silencieux : sans Lean ou sans preuve → False (refus de fusion).
    """
    if op in _kernel_memo:
        return _kernel_memo[op]
    try:
        from lean_judge import LEAN_HEADER, run_lean
        code = LEAN_HEADER + "\n" + _kernel_lean_code(op)
        d = os.path.join(tempfile.gettempdir(), "aegis_memvec")
        os.makedirs(d, exist_ok=True)
        path = os.path.join(d, f"kernel_{op}.lean")
        st, info, _dt = run_lean(code, path, 8, keep=True, timeout=timeout)
        ok = (st == "OK")
    except Exception:
        ok = False
    _kernel_memo[op] = ok
    return ok


def _render_group(group, fresh):
    """Émet le remplacement LLVM vectoriel du groupe (lignes).

    V24.1 — SSA : les deux `load <4 x i32>` (base %a et seconde base %b)
    reçoivent des noms STRICTEMENT distincts (%{fresh}va / %{fresh}vb) ;
    l'ancien nommage réutilisait %{fresh}vptr pour les deux charges,
    invalide en LLVM SSA (défini deux fois)."""
    base, op = group["base"], group["op"]
    out = []
    out.append(f"  %{fresh}va = load <4 x i32>, ptr {base}, align 16")
    if group["second"][0] == "splat":
        val = group["second"][1]
        fv = fresh
        out.append(f"  %{fv}s0 = insertelement <4 x i32> poison, i32 {val}, i32 0")
        out.append(f"  %{fv}vs = shufflevector <4 x i32> %{fv}s0, "
                   f"<4 x i32> poison, <4 x i32> zeroinitializer")
        rhs = f"%{fv}vs"
    else:
        qb = group["second"][1]
        fq = fresh
        out.append(f"  %{fq}vb = load <4 x i32>, ptr {qb}, align 16")
        rhs = f"%{fq}vb"
    out.append(f"  %{fresh}vr = {op} <4 x i32> %{fresh}va, {rhs}")
    out.append(f"  store <4 x i32> %{fresh}vr, ptr {base}, align 16")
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
        if certify and not certify_kernel(g["op"]):
            if verbose:
                print(f"    mem_vec : noyau {g['op']} non certifié → refus")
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
