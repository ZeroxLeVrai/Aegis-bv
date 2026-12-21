"""Rapports d’impact et tests aux limites fail-closed."""

from __future__ import annotations

import os
import random
import re
import tempfile

try:
    from . import uarch_twin
except ImportError:
    import uarch_twin


def energy_report(spec_prog, spec_consts, cand_prog, cand_consts,
                  n_inputs, width=64, arch="x86_64_zen4"):
    try:
        before = uarch_twin.evaluate(spec_prog, spec_consts, n_inputs, width,
                                     arch=arch, use_native=False)
        after = uarch_twin.evaluate(cand_prog, cand_consts, n_inputs, width,
                                    arch=arch, use_native=False)
    except Exception as exc:
        return {"status": "UNAVAILABLE", "reason": type(exc).__name__,
                "model": "analytical_approx"}
    if not before.get("ok") or not after.get("ok"):
        return {"status": "UNAVAILABLE", "before": before, "after": after,
                "model": "analytical_approx"}
    keys = ("cycles", "critical_path", "uops", "code_bytes", "energy_pj")
    if any(key not in before or key not in after for key in keys):
        return {"status": "UNAVAILABLE", "before": before, "after": after,
                "model": "analytical_approx"}
    delta = {key: after[key] - before[key] for key in keys}
    return {"status": "OK", "before": before, "after": after,
            "delta": delta, "model": "analytical_approx",
            "hardware_measurement": False}


def edge_vectors(prog, consts, n_inputs, width=64, count=16, cexs=()):
    try:
        from .ir import prog_on_tests
    except ImportError:
        from ir import prog_on_tests
    mask = (1 << width) - 1
    sign = 1 << (width - 1)
    special = [0, mask, 1, max(0, mask - 1), sign, max(0, sign - 1),
               int("aa" * (width // 8 + 1), 16) & mask,
               int("55" * (width // 8 + 1), 16) & mask]
    vectors = []
    for cex in cexs:
        if isinstance(cex, (list, tuple)) and len(cex) >= n_inputs:
            vector = tuple(int(v) & mask for v in cex[:n_inputs])
            if vector not in vectors:
                vectors.append(vector)
    for index in range(n_inputs):
        for value in special:
            vector = tuple(value if j == index else 0
                           for j in range(n_inputs))
            if vector not in vectors:
                vectors.append(vector)
    rng = random.Random(0xAE615 ^ width ^ n_inputs)
    while len(vectors) < count:
        vector = tuple(rng.getrandbits(width) for _ in range(n_inputs))
        if vector not in vectors:
            vectors.append(vector)
    vectors = vectors[:count]
    expected = prog_on_tests(prog, consts, n_inputs, vectors, width)
    return [{"inputs": list(vector), "output": value}
            for vector, value in zip(vectors, expected)]


def _c_type(width):
    return {8: "uint8_t", 16: "uint16_t", 32: "uint32_t",
            64: "uint64_t"}.get(width)


def _rust_type(width):
    return {8: "u8", 16: "u16", 32: "u32", 64: "u64"}.get(width)


def edge_test_source(result, n_inputs, width=64, language="c", cexs=()):
    try:
        from .emitcode import emit_c, emit_rust
    except ImportError:
        from emitcode import emit_c, emit_rust
    if result.get("status") != "PROVED" or not result.get("lean"):
        raise ValueError("edge tests require an effective Lean proof")
    if language not in ("c", "rust"):
        raise ValueError("language must be c or rust")
    if result.get("width", width) != width or result.get("n_inputs", n_inputs) != n_inputs:
        raise ValueError("edge tests require a proof for the same width and arity")
    if width not in (8, 16, 32, 64):
        raise ValueError("edge test export supports widths 8/16/32/64")
    name = re.sub(r"[^A-Za-z0-9_]", "_", result.get("name") or "aegis_opt")
    vectors = edge_vectors(result["prog"], result["consts"], n_inputs,
                           width, cexs=cexs)
    if language == "c":
        source = emit_c(result, n_inputs, name, width)
        ty = _c_type(width)
        source += "\n#include <assert.h>\n\nvoid test_aegis_edges(void) {\n"
        for index, vector in enumerate(vectors):
            args = ", ".join(f"(uint64_t)0x{value:x}ULL"
                             for value in vector["inputs"])
            expected = f"({ty})0x{vector['output']:x}ULL"
            source += f"    assert({name}({args}) == {expected}); /* vector {index} */\n"
        source += "}\n"
        return source
    source = emit_rust(result, n_inputs, name, width)
    ty = _rust_type(width)
    source += "\n#[cfg(test)]\nmod aegis_edge_tests {\n    use super::*;\n"
    source += "    #[test]\n    fn edge_vectors() {\n"
    for vector in vectors:
        args = ", ".join(f"0x{value:x}{ty}" for value in vector["inputs"])
        expected = f"0x{vector['output']:x}{ty}"
        source += f"        assert_eq!({name}({args}), {expected});\n"
    source += "    }\n}\n"
    return source


def write_edge_test_source(source, path):
    directory = os.path.dirname(os.path.abspath(path)) or "."
    os.makedirs(directory, exist_ok=True)
    fd, tmp = tempfile.mkstemp(prefix=".aegis_edges_", dir=directory, text=True)
    try:
        with os.fdopen(fd, "w", encoding="utf-8") as handle:
            handle.write(source)
        os.replace(tmp, path)
    except BaseException:
        if os.path.exists(tmp):
            os.unlink(tmp)
        raise
    return path


def write_edge_tests(result, path, n_inputs, width=64, language="c", cexs=()):
    source = edge_test_source(result, n_inputs, width, language, cexs)
    return write_edge_test_source(source, path)
