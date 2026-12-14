# Aegis-bv — export C <immintrin.h> / Rust
# std::arch pour les largeurs vectorielles 128 (SSE), 256 (AVX2) et 512
# (AVX-512).
#
# FAIL-CLOSED : statut != PROVED → refus. Preuve CONDITIONNELLE (nsw/nuw,
# chantier 12) → refus : du code inconditionnel ne peut pas porter une
# hypothèse non déchargée. Largeur non vectorielle ou (op, largeur) invalide
# → refus (simd_width_ok). Le code émis n'est JAMAIS produit sans preuve
# Lean 4 BitVec <width> intégrale en amont.
import hashlib
import os
import tempfile

SIMD_ALLOWED = ("vadd32", "vsub32", "vxor128", "vshl32", "vpshufb",
                "vxor256", "vxor512",
                "lut3", "pmaddwd", "vpmovmskb", "vpcmpgtb",
                "vextract32", "vinsert32", "vperm32",
                "vsaddsat32", "vssubsat32",
                "vadd8", "vsub8", "vadd16", "vsub16",
                "vsaddsat8", "vssubsat8", "vsaddsat16", "vssubsat16",
                "vhadd32", "vhxor32", "vselect32")
# 0.4.8 : ops 8/16 → intrinsics natifs (table op → clé de _intrinsics).
_SIMD816_KEY = {"vadd8": "add8", "vsub8": "sub8",
                "vadd16": "add16", "vsub16": "sub16",
                "vsaddsat8": "sadds8", "vssubsat8": "ssubs8",
                "vsaddsat16": "sadds16", "vssubsat16": "ssubs16"}
SIMD_WIDTHS = (128, 256, 512)


class SimdEmitRefused(Exception):
    pass


def _guard(res, n_inputs):
    if not isinstance(res, dict):
        raise SimdEmitRefused("résultat invalide")
    if res.get("status") != "PROVED":
        raise SimdEmitRefused(f"statut {res.get('status')!r} != 'PROVED'")
    if res.get("hypotheses"):
        raise SimdEmitRefused("preuve conditionnelle (nsw/nuw/exact) : "
                              "export inconditionnel refusé")
    width = res.get("width", 128)
    if width not in SIMD_WIDTHS:
        raise SimdEmitRefused(f"export SIMD réservé aux largeurs "
                              f"{SIMD_WIDTHS} (reçu {width})")
    from ir import simd_width_ok
    prog = res.get("prog")
    if not prog:
        raise SimdEmitRefused("programme absent")
    n_base = n_inputs + len(res["consts"])
    for k, inst in enumerate(prog):
        if inst[0] not in SIMD_ALLOWED:
            raise SimdEmitRefused(f"op non exportable : {inst[0]!r}")
        if not simd_width_ok(inst[0], width):
            raise SimdEmitRefused(f"op {inst[0]!r} invalide à width={width}")
        for r in inst[1:4]:
            if not 0 <= r < n_base + k:
                raise SimdEmitRefused(f"registre {r} non SSA")
    return n_base


def _intrinsics(width):
    """Table d'intrinsics (mêmes noms en C <imtrin.h> et Rust std::arch).

    lut3 : _mm*_ternarylogic_epi32 (AVX512VL) ; le C garde un repli #if sur
    formule and/or/not réelle. Rust émet la cible feature correspondante.
    0.4.8 : voies 8/16 — add/sub enveloppés (epi8/epi16) et saturants
    signés (adds/subs) ; 512 exige AVX512BW (feature émis tel quel).
    """
    if width == 128:
        return {"ty": "__m128i", "n64": 2, "feature": "sse2",
                "add": "_mm_add_epi32", "sub": "_mm_sub_epi32",
                "xor": "_mm_xor_si128", "and": "_mm_and_si128",
                "or": "_mm_or_si128", "slli": "_mm_slli_epi32",
                "srai": "_mm_srai_epi32", "srli": "_mm_srli_epi32",
                "ternlog": "_mm_ternarylogic_epi32",
                "set_epi64x": "_mm_set_epi64x",
                "shuf": "_mm_shuffle_epi8",
                "add8": "_mm_add_epi8", "sub8": "_mm_sub_epi8",
                "add16": "_mm_add_epi16", "sub16": "_mm_sub_epi16",
                "sadds8": "_mm_adds_epi8", "ssubs8": "_mm_subs_epi8",
                "sadds16": "_mm_adds_epi16", "ssubs16": "_mm_subs_epi16",
                "zero": "_mm_setzero_si128", "set1": "_mm_set1_epi32"}
    if width == 256:
        return {"ty": "__m256i", "n64": 4, "feature": "avx2",
                "add": "_mm256_add_epi32", "sub": "_mm256_sub_epi32",
                "xor": "_mm256_xor_si256", "and": "_mm256_and_si256",
                "or": "_mm256_or_si256", "slli": "_mm256_slli_epi32",
                "srai": "_mm256_srai_epi32", "srli": "_mm256_srli_epi32",
                "ternlog": "_mm256_ternarylogic_epi32",
                "set_epi64x": "_mm256_set_epi64x",
                "shuf": "_mm256_shuffle_epi8",
                "add8": "_mm256_add_epi8", "sub8": "_mm256_sub_epi8",
                "add16": "_mm256_add_epi16", "sub16": "_mm256_sub_epi16",
                "sadds8": "_mm256_adds_epi8", "ssubs8": "_mm256_subs_epi8",
                "sadds16": "_mm256_adds_epi16", "ssubs16": "_mm256_subs_epi16",
                "zero": "_mm256_setzero_si256", "set1": "_mm256_set1_epi32"}
    if width == 512:
        return {"ty": "__m512i", "n64": 8, "feature": "avx512f,avx512vl,avx512bw",
                "add": "_mm512_add_epi32", "sub": "_mm512_sub_epi32",
                "xor": "_mm512_xor_si512", "and": "_mm512_and_si512",
                "or": "_mm512_or_si512", "slli": "_mm512_slli_epi32",
                "srai": "_mm512_srai_epi32", "srli": "_mm512_srli_epi32",
                "ternlog": "_mm512_ternarylogic_epi32",
                "set_epi64x": "_mm512_set_epi64",
                "shuf": "_mm512_shuffle_epi8",
                "add8": "_mm512_add_epi8", "sub8": "_mm512_sub_epi8",
                "add16": "_mm512_add_epi16", "sub16": "_mm512_sub_epi16",
                "sadds8": "_mm512_adds_epi8", "ssubs8": "_mm512_subs_epi8",
                "sadds16": "_mm512_adds_epi16", "ssubs16": "_mm512_subs_epi16",
                "zero": "_mm512_setzero_si512", "set1": "_mm512_set1_epi32"}
    raise SimdEmitRefused(f"largeur non supportée : {width}")


def _lane0_mask(width, I, lang):
    """Vecteur constant dont seule la voie 0 vaut 0xFFFFFFFF (hi→lo)."""
    lanes = width // 32
    words = [0] * lanes
    words[0] = 0xFFFFFFFF
    qwords = [words[i] | (words[i + 1] << 32) for i in range(0, lanes, 2)]
    if lang == "c":
        parts = ", ".join(f"(int64_t)0x{q:016x}ULL" for q in reversed(qwords))
        return f"{I['set_epi64x']}({parts})"
    parts = ", ".join(f"0x{q:016x}i64" for q in reversed(qwords))
    return f"{I['set_epi64x']}({parts})"


def _extract_scalar(width, name, lane):
    """Extraction scalaire (int C / i32 Rust) de la voie `lane`."""
    if width == 128:
        return f"_mm_extract_epi32({name}, {lane})"
    if width == 256:
        return f"_mm256_extract_epi32({name}, {lane})"
    return (f"_mm_extract_epi32(_mm512_extracti32x4_epi32({name}, "
            f"{lane >> 2}), {lane & 3})")


def _horiz_fold_lines(width, a, b, op, v, I, lang):
    """Réduction horizontale (vhadd32/vhxor32) : fold scalaire des voies
    extraites, puis insertion du résultat dans la voie 0 (voies hautes à
    zéro). C : accumulateur uint32_t (wrapping défini) ; Rust : i32
    wrapping_add. 512 : insertion via _mm512_mask_blend_epi32 (mask 1)."""
    lanes = width // 32
    lines = []
    if lang == "c":
        ty = "uint32_t" if op == "vhadd32" else "int32_t"
        e0 = _extract_scalar(width, a, 0)
        e1 = _extract_scalar(width, b, 0)
        if op == "vhadd32":
            init = f"(uint32_t){e0} + (uint32_t){e1}"
        else:
            init = f"{e0} ^ {e1}"
        lines.append(f"    {ty} h = {init};")
        for k in range(1, lanes):
            ea = _extract_scalar(width, a, k)
            eb = _extract_scalar(width, b, k)
            if op == "vhadd32":
                lines.append(f"    h += (uint32_t){ea} + (uint32_t){eb};")
            else:
                lines.append(f"    h ^= {ea} ^ {eb};")
        hcast = "(int)h"
        if width == 128:
            ins = f"_mm_cvtsi32_si128({hcast})"
        elif width == 256:
            ins = f"_mm256_insert_epi32({I['zero']}(), {hcast}, 0)"
        else:
            ins = (f"_mm512_mask_blend_epi32(1, {I['zero']}(), "
                   f"{I['set1']}({hcast}))")
        lines.append(f"    {I['ty']} {v} = {ins};")
    else:
        if op == "vhadd32":
            init = (f"{_extract_scalar(width, a, 0)}"
                    f".wrapping_add({_extract_scalar(width, b, 0)})")
        else:
            init = f"{_extract_scalar(width, a, 0)} ^ {_extract_scalar(width, b, 0)}"
        lines.append(f"    let mut h: i32 = {init};")
        for k in range(1, lanes):
            ea = _extract_scalar(width, a, k)
            eb = _extract_scalar(width, b, k)
            if op == "vhadd32":
                lines.append(
                    f"    h = h.wrapping_add({ea}).wrapping_add({eb});")
            else:
                lines.append(f"    h ^= {ea} ^ {eb};")
        if width == 128:
            ins = "_mm_cvtsi32_si128(h)"
        elif width == 256:
            ins = "_mm256_insert_epi32::<0>(_mm256_setzero_si256(), h)"
        else:
            ins = (f"_mm512_mask_blend_epi32(1, {I['zero']}(), "
                   f"{I['set1']}(h))")
        lines.append(f"    let {v} = {ins};")
    return lines


def _select32_expr(width, a, b, c):
    """Sélection par voie selon le bit 31 de chaque voie 32.

    blendv est BYTE-granulaire : le masque doit d'abord propager le bit
    31 de chaque voie sur ses 4 octets (_mm*_srai_epi32(c, 31)) ; 512
    utilise _mm512_movepi32_mask (bit 31 par dword, exact)."""
    if width == 128:
        return f"_mm_blendv_epi8({a}, {b}, _mm_srai_epi32({c}, 31))"
    if width == 256:
        return f"_mm256_blendv_epi8({a}, {b}, _mm256_srai_epi32({c}, 31))"
    return f"_mm512_mask_blend_epi32(_mm512_movepi32_mask({c}), {a}, {b})"


def _perm_indices(mask, lanes):
    """Indices de voies (2 bits chacun) d'un masque vperm32 — fail-closed."""
    idx = [(mask >> (2 * k)) & 3 for k in range(lanes)]
    if any(i >= lanes for i in idx):
        raise SimdEmitRefused(
            f"vperm32 : indice de voie hors vecteur ({lanes} voies)")
    return idx


def _perm_control(width, idx, lang):
    """Vecteur de contrôle constant pour permutevar (ordre hi→lo).

    256 : _mm256_set_epi32 (8 voies) ; 512 : _mm512_set_epi32 (16 voies).
    Les indices 0..3 tiennent dans les 3/4 bits lus par
    permutevar8x32/permutexvar — zéro extension implicite exacte."""
    fn = "_mm256_set_epi32" if width == 256 else "_mm512_set_epi32"
    args = ", ".join(str(i) for i in reversed(idx))
    return f"{fn}({args})"


def _sat_expr(a, b, sub, I, width):
    """Saturation signée 32 bits par voie — x86 n'a pas d'intrinsic
    adds/subs_epi32 (seulement 8/16 bits) : séquence exacte
    (équivalence vérifiée contre _sat_lane de ir.py sur tout (a, b)) :
      ovf[31] = ~(a^b)&(a^s) (add) ou (a^b)&(a^s) (sub) ;
      sat = 0x7fffffff + (a >>u 31) ;
      out = (s & ~m) | (sat & m)."""
    add, sub_, xor, and_, or_ = I["add"], I["sub"], I["xor"], I["and"], I["or"]
    srai, srli = I["srai"], I["srli"]
    set1 = I["set1"]
    ones = f"{set1}(-1)"
    s = f"{sub_}({a}, {b})" if sub else f"{add}({a}, {b})"
    x = f"{xor}({a}, {b})"
    y = f"{xor}({a}, {s})"
    cond = f"{and_}({x}, {y})" if sub else f"{and_}({xor}({x}, {ones}), {y})"
    m = f"{srai}({cond}, 31)"
    notm = f"{xor}({m}, {ones})"
    sat = f"{add}({set1}(0x7fffffff), {srli}({a}, 31))"
    return f"{or_}({and_}({s}, {notm}), {and_}({sat}, {m}))"


def _const_decl(width, k, c, I, lang):
    """Déclaration d'une constante vectorielle (n64×64 bits, hi→lo)."""
    n64 = I["n64"]
    words = [(c >> (64 * j)) & ((1 << 64) - 1) for j in range(n64)]
    if lang == "c":
        parts = [f"(int64_t)0x{w:016x}ULL" for w in reversed(words)]
        return (f"    const {I['ty']} c{k} = "
                f"{I['set_epi64x']}({', '.join(parts)});")
    parts = [f"0x{w:016x}i64" for w in reversed(words)]
    return f"    let c{k} = {I['set_epi64x']}({', '.join(parts)});"


def _ternlog_formula(a, b, c, imm, I):
    """Formule and/or/not réelle (repli sans AVX512VL), intrinsics width."""
    ones, zero = "allones", "zero"

    def or_(p, q):
        return f"{I['or']}({p}, {q})"

    def and_(p, q):
        return f"{I['and']}({p}, {q})"

    def not_(p):
        return f"{I['xor']}({p}, {ones})"

    terms = []
    for k in range(8):
        if not (imm >> k) & 1:
            continue
        parts = []
        for expr, bit in ((a, (k >> 2) & 1), (b, (k >> 1) & 1), (c, k & 1)):
            parts.append(expr if bit else not_(expr))
        t = parts[0]
        for p in parts[1:]:
            t = and_(t, p)
        terms.append(t)
    if not terms:
        return zero
    out = terms[0]
    for t in terms[1:]:
        out = or_(out, t)
    return out


def emit_simd_c(res, n_inputs, name="aegis_simd"):
    n_base = _guard(res, n_inputs)
    width = res.get("width", 128)
    prog, consts = res["prog"], res["consts"]
    I = _intrinsics(width)
    sha = hashlib.sha256((res.get("lean") or "").encode()).hexdigest()
    arch = {128: "SSE", 256: "AVX2", 512: "AVX-512"}[width]
    lines = [f"/* Aegis-bv V24 — SIMD prouvé Lean 4 (bv_decide), "
             f"width={width} ({arch}).",
             f" * SHA-256 certificat : {sha}",
             " * MINIMALITÉ NON ÉTABLIE. */",
             "#include <immintrin.h>",
             "#include <stdint.h>", ""]
    from ir import input_names
    inames = input_names(n_inputs)
    args = ", ".join(f"{I['ty']} {n}" for n in inames)
    body = []
    names = list(inames)
    for k, c in enumerate(consts):
        body.append(_const_decl(width, k, c, I, "c"))
        names.append(f"c{k}")
    for k, inst in enumerate(prog):
        op, r1, r2, r3 = inst[0], inst[1], inst[2], inst[3]
        a, b = names[r1], names[r2]
        v = f"t{k}"
        if op == "lut3":
            imm = inst[4] & 0xFF
            body.append(f"    const {I['ty']} allones = {I['set1']}(-1);")
            body.append(f"    const {I['ty']} zero = {I['zero']}();")
            body.append(f"#if defined(__AVX512VL__)")
            body.append(f"    {I['ty']} {v} = "
                        f"{I['ternlog']}({a}, {b}, {names[r3]}, {imm});")
            body.append(f"#else")
            body.append(f"    {I['ty']} {v} = "
                        f"{_ternlog_formula(a, b, names[r3], imm, I)};")
            body.append(f"#endif")
        elif op == "vpmovmskb":
            body.append(f"    {I['ty']} {v} = "
                        f"_mm_cvtsi32_si128(_mm_movemask_epi8({a}));")
        elif op == "vpcmpgtb":
            body.append(f"    {I['ty']} {v} = "
                        f"{I.get('cmpgt8', '_mm_cmpgt_epi8')}({a}, {b});")
        elif op == "vpshufb":
            body.append(f"    {I['ty']} {v} = {I['shuf']}({a}, {names[r2]});")
        elif op == "vsaddsat32" or op == "vssubsat32":
            body.append(f"    {I['ty']} {v} = "
                        f"{_sat_expr(a, b, op == 'vssubsat32', I, width)};")
        elif op in _SIMD816_KEY:
            body.append(f"    {I['ty']} {v} = {I[_SIMD816_KEY[op]]}({a}, {b});")
        elif op in ("vhadd32", "vhxor32"):
            body += _horiz_fold_lines(width, a, b, op, v, I, "c")
        elif op == "vselect32":
            body.append(f"    {I['ty']} {v} = "
                        f"{_select32_expr(width, a, b, names[r3])};")
        elif op == "vextract32":
            lane = int(inst[4]) & (width // 32 - 1)
            body.append(f"    {I['ty']} {v} = {I['and']}("
                        f"{I['set1']}({_extract_scalar(width, a, lane)}), "
                        f"{_lane0_mask(width, I, 'c')});")
        elif op == "vinsert32":
            lane = int(inst[4]) & (width // 32 - 1)
            if width == 128:
                body.append(f"    {I['ty']} {v} = _mm_insert_epi32("
                            f"{a}, _mm_cvtsi128_si32({b}), {lane});")
            elif width == 256:
                body.append(f"    {I['ty']} {v} = _mm256_insert_epi32("
                            f"{a}, _mm256_cvtsi256_si32({b}), {lane});")
            else:
                body.append(f"    {I['ty']} {v} = _mm512_mask_blend_epi32("
                            f"{1 << lane}, {a}, "
                            f"{I['set1']}({_extract_scalar(512, b, 0)}));")
        elif op == "vperm32":
            if r2 < n_inputs or r2 >= n_base:
                raise SimdEmitRefused("vperm32 exige un masque constant")
            mask = consts[r2 - n_inputs]
            if width == 128:
                body.append(f"    {I['ty']} {v} = _mm_shuffle_epi32("
                            f"{a}, {mask & 0xFF});")
            else:
                idx = _perm_indices(mask, width // 32)
                body.append(f"    {I['ty']} {v} = "
                            f"{'_mm256_permutevar8x32_epi32' if width == 256 else '_mm512_permutexvar_epi32'}"
                            f"({a}, {_perm_control(width, idx, 'c')});")
        else:
            fn = (I["add"] if op == "vadd32" else I["sub"] if op == "vsub32"
                  else I["xor"] if op.startswith("vxor") else I["slli"])
            if op == "vshl32":
                s = consts[r2 - n_inputs] & 31
                body.append(f"    {I['ty']} {v} = {fn}({a}, {s});")
            else:
                body.append(f"    {I['ty']} {v} = {fn}({a}, {b});")
        names.append(v)
    body.append(f"    return {names[-1]};")
    lines.append(f"static inline {I['ty']} {name}({args}) {{")
    lines += body
    lines.append("}")
    return "\n".join(lines) + "\n"


# 0.4.5 roadmap 5 — émission Rust NEON (aarch64). FAIL-CLOSED : l'émission
# NEON n'a lieu que si TOUTES les ops du programme sont dans _NEON_OK
# (128 bits) ET que chaque masque vpshufb est une CONSTANTE dont tous les
# octets sont ≤ 15 (index direct) ou ≥ 128 (zéro) — seule plage où
# vqtbl1q_u8 est exactement équivalent à vpshufb. Un contrôle symbolique
# (registre d'entrée ou temporaire) ⇒ pas de variante NEON, chemin x86 seul.
_NEON_OK = {"vadd32", "vsub32", "vxor128", "vshl32", "vpcmpgtb", "vpshufb",
            "vadd8", "vsub8", "vadd16", "vsub16",
            "vsaddsat8", "vssubsat8", "vsaddsat16", "vssubsat16",
            "vhadd32", "vhxor32", "vselect32"}
# 0.4.8 : ops 8/16 NEON — (type scalaire, intrinsic enveloppé/saturant).
_NEON_816 = {"vadd8": ("s8", "vaddq_s8", None),
             "vsub8": ("s8", "vsubq_s8", None),
             "vadd16": ("s16", "vaddq_s16", None),
             "vsub16": ("s16", "vsubq_s16", None),
             "vsaddsat8": ("s8", "vqaddq_s8", None),
             "vssubsat8": ("s8", "vqsubq_s8", None),
             "vsaddsat16": ("s16", "vqaddq_s16", None),
             "vssubsat16": ("s16", "vqsubq_s16", None)}


def _neon_eligible(prog, consts, n_inputs, width):
    if width != 128:
        return False
    n_base = n_inputs + len(consts)
    for inst in prog:
        op = inst[0]
        if op not in _NEON_OK:
            return False
        if op == "vpshufb":
            r2 = inst[2]
            if r2 < n_inputs or r2 >= n_base:
                return False
            c = consts[r2 - n_inputs]
            for byte_i in range(16):
                b = (c >> (8 * byte_i)) & 0xFF
                if 16 <= b <= 127:
                    return False
    return True


def _neon_const(width, k, c):
    lo = c & ((1 << 64) - 1)
    hi = (c >> 64) & ((1 << 64) - 1)
    return (f"    let c{k} = vreinterpretq_s32_u32(vcombine_u32("
            f"vcreate_u32(0x{lo:016x}u64, "
            f"vcreate_u32(0x{hi:016x}u64))));")


def _neon_body(prog, consts, n_inputs, inames):
    """Corps Rust NEON (types int32x4_t, reinterprets explicites)."""
    body = []
    names = list(inames)
    for k, c in enumerate(consts):
        body.append(_neon_const(128, k, c))
        names.append(f"c{k}")
    for k, inst in enumerate(prog):
        op, r1, r2, r3 = inst[0], inst[1], inst[2], inst[3]
        a, b = names[r1], names[r2]
        v = f"t{k}"
        if op == "vadd32":
            body.append(f"    let {v} = vaddq_s32({a}, {b});")
        elif op == "vsub32":
            body.append(f"    let {v} = vsubq_s32({a}, {b});")
        elif op == "vxor128":
            body.append(f"    let {v} = veorq_s32({a}, {b});")
        elif op == "vshl32":
            s = consts[r2 - n_inputs] & 31
            body.append(f"    let {v} = vshlq_n_s32({a}, {s});")
        elif op in _NEON_816:
            st, fn, _x = _NEON_816[op]
            body.append(f"    let {v} = vreinterpretq_s32_{st}({fn}("
                        f"vreinterpretq_{st}_s32({a}), "
                        f"vreinterpretq_{st}_s32({b})));")
        elif op == "vpcmpgtb":
            body.append(f"    let {v} = vreinterpretq_s32_s8(vcltq_s8("
                        f"vreinterpretq_s8_s32({b}), "
                        f"vreinterpretq_s8_s32({a})));")
        elif op == "vpshufb":
            body.append(f"    let {v} = vreinterpretq_s32_u8(vqtbl1q_u8("
                        f"vreinterpretq_u8_s32({a}), "
                        f"vreinterpretq_u8_s32({names[r2]})));")
        elif op == "vselect32":
            body.append(f"    let {v} = vbslq_s32("
                        f"vshrq_n_s32({names[r3]}, 31), {b}, {a});")
        elif op in ("vhadd32", "vhxor32"):
            if op == "vhadd32":
                fold = (f"vaddvq_s32(vaddq_s32({a}, {b}))")
            else:
                fold = (f"vgetq_lane_s32(veorq_s32({a}, {b}), 0)"
                        f" ^ vgetq_lane_s32(veorq_s32({a}, {b}), 1)"
                        f" ^ vgetq_lane_s32(veorq_s32({a}, {b}), 2)"
                        f" ^ vgetq_lane_s32(veorq_s32({a}, {b}), 3)")
            body.append(f"    let h: i32 = {fold};")
            body.append(f"    let {v} = vcombine_s32("
                        f"vset_lane_s32(h, vdup_n_s32(0)), vdup_n_s32(0));")
        names.append(v)
    body.append(f"    {names[-1]}")
    return body


def emit_simd_rust(res, n_inputs, name="aegis_simd"):
    n_base = _guard(res, n_inputs)
    width = res.get("width", 128)
    prog, consts = res["prog"], res["consts"]
    I = _intrinsics(width)
    sha = hashlib.sha256((res.get("lean") or "").encode()).hexdigest()
    neon = _neon_eligible(prog, consts, n_inputs, width)
    lines = ["// Aegis-bv V24 — SIMD prouvé Lean 4 (bv_decide), "
             f"width={width}.",
             "// MINIMALITÉ NON ÉTABLIE.",
             "#[cfg(target_arch = \"x86_64\")]",
             "use std::arch::x86_64::*;", ""]
    if neon:
        lines += ["#[cfg(target_arch = \"aarch64\")]",
                  "use std::arch::aarch64::*;", ""]
    from ir import input_names
    inames = input_names(n_inputs)
    args = ", ".join(f"{n}: {I['ty']}" for n in inames)
    body = ["    #![allow(unused_variables)]"]
    names = list(inames)
    for k, c in enumerate(consts):
        body.append(_const_decl(width, k, c, I, "rust"))
        names.append(f"c{k}")
    for k, inst in enumerate(prog):
        op, r1, r2, r3 = inst[0], inst[1], inst[2], inst[3]
        a, b = names[r1], names[r2]
        v = f"t{k}"
        if op == "lut3":
            imm = inst[4] & 0xFF
            body.append(f"    let allones = {I['set1']}(-1);")
            body.append(f"    let zero = {I['zero']}();")
            body.append(f"    let {v} = "
                        f"{I['ternlog']}({a}, {b}, {names[r3]}, {imm});")
        elif op == "vpmovmskb":
            body.append(f"    let {v} = "
                        f"_mm_cvtsi32_si128(_mm_movemask_epi8({a}));")
        elif op == "vpcmpgtb":
            body.append(f"    let {v} = "
                        f"{I.get('cmpgt8', '_mm_cmpgt_epi8')}({a}, {b});")
        elif op == "vpshufb":
            body.append(f"    let {v} = {I['shuf']}({a}, {names[r2]});")
        elif op == "vsaddsat32" or op == "vssubsat32":
            body.append(f"    let {v} = "
                        f"{_sat_expr(a, b, op == 'vssubsat32', I, width)};")
        elif op in _SIMD816_KEY:
            body.append(f"    let {v} = {I[_SIMD816_KEY[op]]}({a}, {b});")
        elif op in ("vhadd32", "vhxor32"):
            body += _horiz_fold_lines(width, a, b, op, v, I, "rust")
        elif op == "vselect32":
            body.append(f"    let {v} = "
                        f"{_select32_expr(width, a, b, names[r3])};")
        elif op == "vextract32":
            lane = int(inst[4]) & (width // 32 - 1)
            body.append(f"    let {v} = {I['and']}("
                        f"{I['set1']}({_extract_scalar(width, a, lane)}), "
                        f"{_lane0_mask(width, I, 'rust')});")
        elif op == "vinsert32":
            lane = int(inst[4]) & (width // 32 - 1)
            if width == 128:
                body.append(f"    let {v} = _mm_insert_epi32("
                            f"{a}, _mm_cvtsi128_si32({b}), {lane});")
            elif width == 256:
                body.append(f"    let {v} = _mm256_insert_epi32("
                            f"{a}, _mm256_cvtsi256_si32({b}), {lane});")
            else:
                body.append(f"    let {v} = _mm512_mask_blend_epi32("
                            f"{1 << lane}, {a}, "
                            f"{I['set1']}({_extract_scalar(512, b, 0)}));")
        elif op == "vperm32":
            if r2 < n_inputs or r2 >= n_base:
                raise SimdEmitRefused("vperm32 exige un masque constant")
            mask = consts[r2 - n_inputs]
            if width == 128:
                body.append(f"    let {v} = _mm_shuffle_epi32("
                            f"{a}, {mask & 0xFF});")
            else:
                idx = _perm_indices(mask, width // 32)
                body.append(f"    let {v} = "
                            f"{'_mm256_permutevar8x32_epi32' if width == 256 else '_mm512_permutexvar_epi32'}"
                            f"({a}, {_perm_control(width, idx, 'rust')});")
        else:
            fn = (I["add"] if op == "vadd32" else I["sub"] if op == "vsub32"
                  else I["xor"] if op.startswith("vxor") else I["slli"])
            if op == "vshl32":
                s = consts[r2 - n_inputs] & 31
                body.append(f"    let {v} = {fn}({a}, {s});")
            else:
                body.append(f"    let {v} = {fn}({a}, {b});")
        names.append(v)
    body.append(f"    {names[-1]}")
    feats = ",".join(I["feature"].split(","))
    if any(p[0] == "vpshufb" for p in prog) and "ssse3" not in feats:
        feats = f"{feats},ssse3" if feats else "ssse3"
    if any(p[0] in ("vextract32", "vinsert32", "vhadd32", "vhxor32",
                    "vselect32") for p in prog) \
            and "sse4.1" not in feats:
        feats = f"{feats},sse4.1" if feats else "sse4.1"
    if neon:
        lines.append("#[cfg(target_arch = \"x86_64\")]")
    lines.append(f"#[target_feature(enable = \"{feats}\")]")
    lines.append(f"pub unsafe fn {name}({args}) -> {I['ty']} {{")
    lines += body
    lines.append("}")
    if neon:
        lines += ["",
                  "#[cfg(target_arch = \"aarch64\")]",
                  "#[target_feature(enable = \"neon\")]",
                  f"pub unsafe fn {name}({', '.join(n_ + ': int32x4_t' for n_ in inames)}) -> int32x4_t {{",
                  "    #![allow(unused_variables)]"]
        lines += _neon_body(prog, consts, n_inputs, inames)
        lines.append("}")
    return "\n".join(lines) + "\n"


def write_simd(res, path, lang, n_inputs, name="aegis_simd"):
    src = (emit_simd_c(res, n_inputs, name) if lang == "c"
           else emit_simd_rust(res, n_inputs, name))
    d = os.path.dirname(os.path.abspath(path)) or "."
    os.makedirs(d, exist_ok=True)
    fd, tmp = tempfile.mkstemp(prefix=".aegis_simd_", dir=d)
    try:
        with os.fdopen(fd, "w", encoding="utf-8") as f:
            f.write(src); f.flush(); os.fsync(f.fileno())
        os.replace(tmp, path)
    except BaseException:
        if os.path.exists(tmp):
            os.remove(tmp)
        raise
    return path
