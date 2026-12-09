"""V21.3 chantier 11 — export C <immintrin.h> / Rust std::arch.

FAIL-CLOSED : statut != PROVED → refus. Preuve CONDITIONNELLE (nsw/nuw,
chantier 12) → refus : du code inconditionnel ne peut pas porter une
hypothèse non déchargée.
"""
import hashlib
import os
import tempfile

SIMD_ALLOWED = ("vadd32", "vsub32", "vxor128", "vshl32", "vpshufb",
                "lut3", "pmaddwd", "vpmovmskb")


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
    if res.get("width", 128) != 128:
        raise SimdEmitRefused("export SIMD réservé à width=128")
    prog = res.get("prog")
    if not prog:
        raise SimdEmitRefused("programme absent")
    n_base = n_inputs + len(res["consts"])
    for k, inst in enumerate(prog):
        if inst[0] not in SIMD_ALLOWED:
            raise SimdEmitRefused(f"op non exportable : {inst[0]!r}")
        for r in inst[1:4]:
            if not 0 <= r < n_base + k:
                raise SimdEmitRefused(f"registre {r} non SSA")
    return n_base


_C = {
    "vadd32": "_mm_add_epi32({a}, {b})",
    "vsub32": "_mm_sub_epi32({a}, {b})",
    "vxor128": "_mm_xor_si128({a}, {b})",
    "vshl32": "_mm_slli_epi32({a}, {s})",
    "vpshufb": "_mm_shuffle_epi8({a}, {b})",
    "pmaddwd": "_mm_madd_epi16({a}, {b})",
}
_RS = {
    "vadd32": "_mm_add_epi32({a}, {b})",
    "vsub32": "_mm_sub_epi32({a}, {b})",
    "vxor128": "_mm_xor_si128({a}, {b})",
    "vshl32": "_mm_slli_epi32({a}, {s})",
    "vpshufb": "_mm_shuffle_epi8({a}, {b})",
    "pmaddwd": "_mm_madd_epi16({a}, {b})",
}


def _ternlog_c(a, b, c, imm):
    return (f"#if defined(__AVX512VL__)\n"
            f"    _mm_ternarylogic_epi32({a}, {b}, {c}, {imm})\n"
            f"#else\n"
            f"    _mm_or_si128(_mm_and_si128({a}, {b}), "
            f"_mm_andnot_si128({a}, {c})) /* imm={imm} : voir formule */\n"
            f"#endif")


def _ternlog_formula(a, b, c, imm, or_, and_, not_, ones):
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
        return ones
    out = terms[0]
    for t in terms[1:]:
        out = or_(out, t)
    return out


def emit_simd_c(res, n_inputs, name="aegis_simd"):
    n_base = _guard(res, n_inputs)
    prog, consts = res["prog"], res["consts"]
    sha = hashlib.sha256((res.get("lean") or "").encode()).hexdigest()
    lines = ["/* Aegis-bv V21.3 — SIMD prouvé Lean 4 (bv_decide).",
             f" * SHA-256 certificat : {sha}",
             " * MINIMALITÉ NON ÉTABLIE. */",
             "#include <immintrin.h>",
             "#include <stdint.h>", ""]
    args = "__m128i x" + (", __m128i y" if n_inputs == 2 else "")
    body = []
    names = ["x"] + (["y"] if n_inputs == 2 else [])
    for k, c in enumerate(consts):
        lo = c & ((1 << 64) - 1); hi = (c >> 64) & ((1 << 64) - 1)
        body.append(f"    const __m128i c{k} = "
                    f"_mm_set_epi64x((int64_t)0x{hi:016x}ULL, "
                    f"(int64_t)0x{lo:016x}ULL);")
        names.append(f"c{k}")
    for k, inst in enumerate(prog):
        op, r1, r2, r3 = inst[0], inst[1], inst[2], inst[3]
        a, b = names[r1], names[r2]
        v = f"t{k}"
        if op == "lut3":
            e = _ternlog_formula(a, b, names[r3], inst[4],
                                 lambda p, q: f"_mm_or_si128({p}, {q})",
                                 lambda p, q: f"_mm_and_si128({p}, {q})",
                                 lambda p: f"_mm_xor_si128({p}, allones)",
                                 "zero")
            body.append("    const __m128i allones = "
                        "_mm_set1_epi32(-1);")
            body.append("    const __m128i zero = _mm_setzero_si128();")
            body.append(f"    __m128i {v} = {e};")
        elif op == "vpmovmskb":
            body.append(f"    __m128i {v} = "
                        f"_mm_cvtsi32_si128(_mm_movemask_epi8({a}));")
        else:
            s = consts[r2 - n_inputs] & 31 if op == "vshl32" else 0
            body.append(f"    __m128i {v} = "
                        + _C[op].format(a=a, b=b, s=s) + ";")
        names.append(v)
    body.append(f"    return {names[-1]};")
    lines.append(f"static inline __m128i {name}({args}) {{")
    lines += body
    lines.append("}")
    return "\n".join(lines) + "\n"


def emit_simd_rust(res, n_inputs, name="aegis_simd"):
    n_base = _guard(res, n_inputs)
    prog, consts = res["prog"], res["consts"]
    sha = hashlib.sha256((res.get("lean") or "").encode()).hexdigest()
    lines = ["// Aegis-bv V21.3 — SIMD prouvé Lean 4 (bv_decide).",
             f"// SHA-256 certificat : {sha}",
             "// MINIMALITÉ NON ÉTABLIE.",
             "#[cfg(target_arch = \"x86_64\")]",
             "use std::arch::x86_64::*;", ""]
    args = "x: __m128i" + (", y: __m128i" if n_inputs == 2 else "")
    body = ["    #![allow(unused_variables)]"]
    names = ["x"] + (["y"] if n_inputs == 2 else [])
    for k, c in enumerate(consts):
        lo = c & ((1 << 64) - 1); hi = (c >> 64) & ((1 << 64) - 1)
        body.append(f"    let c{k} = _mm_set_epi64x(0x{hi:016x}i64, "
                    f"0x{lo:016x}i64);")
        names.append(f"c{k}")
    for k, inst in enumerate(prog):
        op, r1, r2, r3 = inst[0], inst[1], inst[2], inst[3]
        a, b = names[r1], names[r2]
        v = f"t{k}"
        if op == "lut3":
            e = _ternlog_formula(a, b, names[r3], inst[4],
                                 lambda p, q: f"_mm_or_si128({p}, {q})",
                                 lambda p, q: f"_mm_and_si128({p}, {q})",
                                 lambda p: f"_mm_xor_si128({p}, allones)",
                                 "zero")
            body.append("    let allones = _mm_set1_epi32(-1);")
            body.append("    let zero = _mm_setzero_si128();")
            body.append(f"    let {v} = {e};")
        elif op == "vpmovmskb":
            body.append(f"    let {v} = "
                        f"_mm_cvtsi32_si128(_mm_movemask_epi8({a}));")
        else:
            s = consts[r2 - n_inputs] & 31 if op == "vshl32" else 0
            body.append(f"    let {v} = " + _RS[op].format(a=a, b=b, s=s) + ";")
        names.append(v)
    body.append(f"    {names[-1]}")
    lines.append("#[target_feature(enable = \"sse2\")]")
    lines.append(f"pub unsafe fn {name}({args}) -> __m128i {{")
    lines += body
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
