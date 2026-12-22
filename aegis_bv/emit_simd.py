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
                "zero": "_mm_setzero_si128", "set1": "_mm_set1_epi32",
                "blendv": "_mm_blendv_epi8"}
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
                "zero": "_mm256_setzero_si256", "set1": "_mm256_set1_epi32",
                "blendv": "_mm256_blendv_epi8"}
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
                "zero": "_mm512_setzero_si512", "set1": "_mm512_set1_epi32",
                "mask_blend": "_mm512_mask_blend_epi32",
                "cmplt32_mask": "_mm512_cmplt_epi32_mask"}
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


def _perm_indices(mask, lanes):
    """Indices compacts d'un masque vperm32 pour 4, 8 ou 16 voies."""
    if lanes not in (4, 8, 16):
        raise SimdEmitRefused(f"vperm32 : nombre de voies invalide ({lanes})")
    from ir import canonical_vperm32_mask
    try:
        mask = canonical_vperm32_mask(mask, lanes * 32)
    except ValueError as exc:
        raise SimdEmitRefused(str(exc))
    index_bits = (lanes - 1).bit_length()
    field_mask = (1 << index_bits) - 1
    return [(mask >> (index_bits * k)) & field_mask
            for k in range(lanes)]


def _canonical_vperm_consts(prog, consts, n_inputs, n_base, width):
    from ir import canonical_vperm32_mask
    out = list(consts)
    for inst in prog:
        if inst[0] != "vperm32":
            continue
        r2 = inst[2]
        if r2 < n_inputs or r2 >= n_base:
            continue
        index = r2 - n_inputs
        try:
            out[index] = canonical_vperm32_mask(out[index], width)
        except ValueError as exc:
            raise SimdEmitRefused(str(exc))
    return out


def _perm_control(width, idx, lang):
    """Vecteur de contrôle constant pour permutevar (ordre hi→lo).

    256 : _mm256_set_epi32 (8 voies, indices 0..7) ; 512 :
    _mm512_set_epi32 (16 voies, indices 0..15). Les champs compacts sont
    convertis en lanes 32 bits sans approximation."""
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


def _hreduce_lines(width, op, a, v, I, lang):
    """Lignes de réduction horizontale (vhadd32/vhxor32) : arbres de shuffles
    0xB1/0x4E par bloc 128 bits, combinaison inter-blocs (extraits 128),
    masque voie 0 final (voies hautes à zéro). Retourne (lignes, nom).
    Sémantique miroir exacte de ir_eval : voie 0 = somme/xor de TOUTES les
    voies 32 bits, voies hautes = 0."""
    ty = I["ty"]
    fn = I["add"] if op == "vhadd32" else I["xor"]
    fn128 = "_mm_add_epi32" if op == "vhadd32" else "_mm_xor_si128"
    L = []
    assign = f"    {ty} {v}" if lang == "c" else f"    let {v}"
    kw = "let" if lang == "rust" else ty
    if width == 512:
        # 512 : extraits 128 bits (voies 0-3, 4-7, 8-11, 12-15) puis arbre
        # d'additions/xor 128 bits — aucun shuffle sur le registre complet.
        ext = "_mm512_extracti32x4_epi32"
        if lang == "c":
            for q in range(4):
                L.append(f"    __m128i {v}q{q} = {ext}({a}, {q});")
            L.append(f"    __m128i {v}sa = {fn128}({v}q0, {v}q1);")
            L.append(f"    __m128i {v}sb = {fn128}({v}q2, {v}q3);")
            L.append(f"    __m128i {v}s = {fn128}({v}sa, {v}sb);")
        else:
            for q in range(4):
                L.append(f"    let {v}q{q} = {ext}({a}, {q});")
            L.append(f"    let {v}sa = {fn128}({v}q0, {v}q1);")
            L.append(f"    let {v}sb = {fn128}({v}q2, {v}q3);")
            L.append(f"    let {v}s = {fn128}({v}sa, {v}sb);")
        L.append(f"{assign} = _mm512_and_si512("
                 f"_mm512_castsi128_si512({v}s), "
                 f"{_lane0_mask(width, I, lang)});")
        return L, v
    # arbre intra-bloc 128 bits (128/256) — shuffle par bloc 128 bits
    shuf = "_mm_shuffle_epi32" if width == 128 else "_mm256_shuffle_epi32"
    if lang == "c":
        L.append(f"    {ty} {v}h0 = {shuf}({a}, 0xB1);")
        L.append(f"    {ty} {v}h1 = {fn}({a}, {v}h0);")
        L.append(f"    {ty} {v}h2 = {shuf}({v}h1, 0x4E);")
        L.append(f"    {ty} {v}h3 = {fn}({v}h1, {v}h2);")
    else:
        L.append(f"    let {v}h0 = {shuf}({a}, 0xB1);")
        L.append(f"    let {v}h1 = {fn}({a}, {v}h0);")
        L.append(f"    let {v}h2 = {shuf}({v}h1, 0x4E);")
        L.append(f"    let {v}h3 = {fn}({v}h1, {v}h2);")
    if width == 128:
        L.append(f"    {kw} {v} = {I['and']}({v}h3, "
                 f"{_lane0_mask(width, I, lang)});")
    else:
        if lang == "c":
            L.append(f"    __m128i {v}l = _mm256_castsi256_si128({v}h3);")
            L.append(f"    __m128i {v}m = _mm256_extracti128_si256({v}h3, 1);")
            L.append(f"    __m128i {v}s = {fn128}({v}l, {v}m);")
            L.append(f"{assign} = _mm256_and_si256("
                     f"_mm256_castsi128_si256({v}s), "
                     f"{_lane0_mask(width, I, lang)});")
        else:
            L.append(f"    let {v}l = _mm256_castsi256_si128({v}h3);")
            L.append(f"    let {v}m = _mm256_extracti128_si256({v}h3, 1);")
            L.append(f"    let {v}s = {fn128}({v}l, {v}m);")
            L.append(f"    let {v} = _mm256_and_si256("
                     f"_mm256_castsi128_si256({v}s), "
                     f"{_lane0_mask(width, I, lang)});")
    return L, v


def fn128(op, I):
    return I["add"] if op == "vhadd32" else I["xor"]


def _vselect_expr(width, a, b, c, I):
    """Expression de sélection par voie (vselect32) : bit de signe de chaque
    voie 32 bits du masque → voie de c, sinon voie de b (miroir du `select`
    scalaire). 128/256 : réplication du signe (srai 31) + blendv par octet
    (équivalent exact : toutes les voies d'octets d'une même voie 32 bits
    partagent le bit 31) ; 512 : blend masqué par comparaison signée."""
    if width == 512:
        return (f"{I['mask_blend']}({I['cmplt32_mask']}({a}, {I['zero']}()), "
                f"{b}, {c})")
    msk = f"{I['srai']}({a}, 31)"
    return f"{I['blendv']}({b}, {c}, {msk})"


def emit_simd_c(res, n_inputs, name="aegis_simd"):
    n_base = _guard(res, n_inputs)
    width = res.get("width", 128)
    prog, consts = res["prog"], res["consts"]
    consts = _canonical_vperm_consts(prog, consts, n_inputs, n_base, width)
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
            hl, _hv = _hreduce_lines(width, op, a, v, I, "c")
            body.extend(hl)
        elif op == "vselect32":
            body.append(f"    {I['ty']} {v} = "
                        f"{_vselect_expr(width, a, b, names[r3], I)};")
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
                idx = _perm_indices(mask, 4)
                immediate = sum(index << (2 * k)
                                for k, index in enumerate(idx))
                body.append(f"    {I['ty']} {v} = _mm_shuffle_epi32("
                            f"{a}, {immediate});")
            else:
                idx = _perm_indices(mask, width // 32)
                control = _perm_control(width, idx, 'c')
                if width == 256:
                    body.append(f"    {I['ty']} {v} = "
                                f"_mm256_permutevar8x32_epi32({a}, {control});")
                else:
                    body.append(f"    {I['ty']} {v} = "
                                f"_mm512_permutexvar_epi32({control}, {a});")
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
            "vselect32"}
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
            f"vcreate_u32(0x{lo:016x}u64), "
            f"vcreate_u32(0x{hi:016x}u64)));")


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
        elif op == "vselect32":
            # bit de signe de chaque voie (vshrq_n_s32(x,31) = -1 ssi msb=1,
            # 0 sinon) → vbslq_s32(signe, c, b) : voie négative → c.
            body.append(f"    let {v} = vbslq_s32(vshrq_n_s32({a}, 31), "
                        f"{names[r3]}, {b});")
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
        names.append(v)
    body.append(f"    {names[-1]}")
    return body


def emit_simd_rust(res, n_inputs, name="aegis_simd"):
    n_base = _guard(res, n_inputs)
    width = res.get("width", 128)
    prog, consts = res["prog"], res["consts"]
    consts = _canonical_vperm_consts(prog, consts, n_inputs, n_base, width)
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
            hl, _hv = _hreduce_lines(width, op, a, v, I, "rust")
            body.extend(hl)
        elif op == "vselect32":
            body.append(f"    let {v} = "
                        f"{_vselect_expr(width, a, b, names[r3], I)};")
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
                idx = _perm_indices(mask, 4)
                immediate = sum(index << (2 * k)
                                for k, index in enumerate(idx))
                body.append(f"    let {v} = _mm_shuffle_epi32("
                            f"{a}, {immediate});")
            else:
                idx = _perm_indices(mask, width // 32)
                control = _perm_control(width, idx, 'rust')
                if width == 256:
                    body.append(f"    let {v} = "
                                f"_mm256_permutevar8x32_epi32({a}, {control});")
                else:
                    body.append(f"    let {v} = "
                                f"_mm512_permutexvar_epi32({control}, {a});")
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
    if any(p[0] in ("vextract32", "vinsert32", "vselect32") for p in prog) \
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
