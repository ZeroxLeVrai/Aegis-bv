"""Outils source fail-closed pour les fonctions C/Rust pures et les audits."""

from __future__ import annotations

import difflib
import json
import keyword
import os
import re
import shutil
import tempfile
from dataclasses import dataclass

try:
    from . import frontend
except ImportError:
    import frontend


@dataclass
class SourceFunction:
    name: str
    language: str
    start: int
    body_start: int
    body_end: int
    end: int
    params: list
    expression: str | None
    hot: bool


class SourceRefused(ValueError):
    pass


class PatchRefused(SourceRefused):
    pass


def _close_brace(text, opening):
    depth = 0
    i = opening
    state = "code"
    quote = ""
    while i < len(text):
        ch = text[i]
        nxt = text[i + 1] if i + 1 < len(text) else ""
        if state == "line":
            if ch == "\n":
                state = "code"
        elif state == "block":
            if ch == "*" and nxt == "/":
                state = "code"
                i += 1
        elif state == "string":
            if ch == "\\":
                i += 1
            elif ch == quote:
                state = "code"
        else:
            if ch == "/" and nxt == "/":
                state = "line"
                i += 1
            elif ch == "/" and nxt == "*":
                state = "block"
                i += 1
            elif ch in ("\"", "'"):
                state = "string"
                quote = ch
            elif ch == "{":
                depth += 1
            elif ch == "}":
                depth -= 1
                if depth == 0:
                    return i
        i += 1
    return -1


def _params(language, text):
    if not text.strip() or text.strip() == "void":
        return []
    out = []
    for raw in text.split(","):
        raw = raw.strip()
        if language == "rust":
            m = re.match(r"(?:mut\s+)?([A-Za-z_]\w*)\s*:\s*(.+)$", raw)
            if not m:
                raise SourceRefused(f"paramètre Rust non supporté : {raw}")
            out.append((m.group(1), m.group(2).strip()))
        else:
            m = re.match(r"(.+?)\s+([A-Za-z_]\w*)$", raw)
            if not m:
                raise SourceRefused(f"paramètre C non supporté : {raw}")
            out.append((m.group(2), m.group(1).strip()))
    return out


def _width(params):
    if not params:
        raise SourceRefused("au moins un paramètre entier est requis")
    widths = set()
    for _name, ty in params:
        normalized = re.sub(r"\s+", " ", ty.strip().lower())
        if any(marker in normalized for marker in ("*", "[", "&", "<")):
            raise SourceRefused("les paramètres pointeurs/références ne sont pas supportés")
        m = re.search(r"\bu?int(8|16|32|64|128)_t\b", normalized)
        if m is None:
            m = re.search(r"\b[iu](8|16|32|64|128)\b", normalized)
        if m is None:
            raise SourceRefused(f"type de paramètre non supporté : {ty}")
        widths.add(int(m.group(1)))
    if len(widths) != 1:
        raise SourceRefused("largeurs de paramètres incompatibles")
    return widths.pop()


def _expression(language, body):
    text = body.strip()
    if language == "c":
        m = re.match(r"^return\s+(.+?);$", text, re.S)
        return m.group(1).strip() if m else None
    m = re.match(r"^(?:return\s+)?(.+?);?$", text, re.S)
    if not m:
        return None
    value = m.group(1).strip()
    if not value or "\n" in value and any(
            line.strip().startswith(("let ", "pub ", "fn ")) for line in value.splitlines()):
        return None
    return value


def source_functions(text, language=None):
    language = language or ("rust" if re.search(r"\bfn\s+\w+\s*\(", text) else "c")
    if language == "rust":
        pattern = re.compile(
            r"(?P<prefix>(?:\s*#\[[^\]]*\]\s*|\s*pub(?:\([^)]*\))?\s+|"
            r"\s*(?:const|unsafe|async)\s+|\s*extern\s+(?:\"[^\"]*\"\s+)?)*)fn\s+"
            r"(?P<name>[A-Za-z_]\w*)\s*\((?P<params>[^)]*)\)\s*"
            r"(?:->\s*[^{]+)?\{")
    else:
        pattern = re.compile(
            r"(?P<prefix>(?:__attribute__\s*\(\([^)]*\)\)\s*)*)"
            r"(?P<ret>[A-Za-z_][\w\s\*]*?)\s+"
            r"(?P<name>[A-Za-z_]\w*)\s*\((?P<params>[^)]*)\)\s*\{")
    out = []
    occupied = []
    for match in pattern.finditer(text):
        if occupied and match.start() < occupied[-1]:
            continue
        opening = match.end() - 1
        closing = _close_brace(text, opening)
        if closing < 0:
            continue
        try:
            params = _params(language, match.group("params"))
        except SourceRefused:
            continue
        prefix = match.group("prefix") or ""
        header = text[match.start():match.end()]
        hot = bool(re.search(r"#\[hot\]|__attribute__\s*\(\([^)]*\bhot\b", prefix + header))
        body = text[opening + 1:closing]
        out.append(SourceFunction(
            name=match.group("name"), language=language,
            start=match.start(), body_start=opening, body_end=closing,
            end=closing + 1, params=params,
            expression=_expression(language, body), hot=hot))
        occupied.append(closing + 1)
    return out


def _rename_expression(expression, params):
    if len(params) > 2:
        raise SourceRefused("au plus deux paramètres sont supportés")
    names = [name for name, _ty in params]
    if len(set(names)) != len(names):
        raise SourceRefused("noms de paramètres dupliqués")
    renaming = {name: "xy"[index] for index, name in enumerate(names)}
    return re.sub(r"\b[A-Za-z_]\w*\b",
                  lambda match: renaming.get(match.group(0), match.group(0)),
                  expression)


def program_from_source(text, language=None, name=None, hot_only=False):
    functions = source_functions(text, language)
    if hot_only:
        functions = [func for func in functions if func.hot]
    if name is not None:
        functions = [f for f in functions if f.name == name]
    errors = []
    for func in functions:
        if not func.expression:
            errors.append(f"{func.name}: expression de retour non supportée")
            continue
        try:
            width = _width(func.params)
            if width not in (8, 16, 32, 64):
                raise SourceRefused(f"largeur source non supportée : {width}")
            expression = _rename_expression(func.expression, func.params)
            prog, consts, n_inputs = frontend.parse_expr(
                expression, len(func.params), width=width)
            if n_inputs != len(func.params):
                raise SourceRefused("l’expression utilise une entrée non déclarée")
            return {"function": func, "prog": prog, "consts": consts,
                    "n_inputs": n_inputs, "width": width,
                    "language": func.language, "text": text}
        except (ValueError, TypeError) as exc:
            errors.append(f"{func.name}: {exc}")
    raise SourceRefused("; ".join(errors) or "aucune fonction C/Rust pure supportée")


def program_from_path(path, name=None, hot_only=False):
    with open(path, encoding="utf-8") as handle:
        text = handle.read()
    if path.lower().endswith(".ll"):
        if hot_only:
            names = hot_function_names(text)
            if not names:
                raise SourceRefused("aucune fonction hot dans le module LLVM")
        prog, consts, n_inputs, cfg = frontend.parse_ll(text, return_cfg=True)
        return {"prog": prog, "consts": consts, "n_inputs": n_inputs,
                "width": 64, "language": "llvm", "text": text, "cfg": cfg}
    language = "rust" if path.lower().endswith((".rs", ".rust")) else "c"
    return program_from_source(text, language=language, name=name,
                               hot_only=hot_only)


def _generated_body(source, language, result, function):
    try:
        from .emitcode import emit_c, emit_rust
        from .ir import input_names
    except ImportError:
        from emitcode import emit_c, emit_rust
        from ir import input_names
    proved = dict(result)
    if proved.get("status") != "PROVED" or not proved.get("lean"):
        raise PatchRefused("preuve Lean absente du résultat")
    n_inputs = len(function.params)
    source_width = _width(function.params)
    width = result.get("width", source_width)
    if width != source_width or result.get("n_inputs", n_inputs) != n_inputs:
        raise PatchRefused("la preuve ne correspond pas à la fonction source")
    generated = (emit_c(proved, n_inputs, function.name, width)
                 if language == "c" else
                 emit_rust(proved, n_inputs, function.name, width))
    functions = [func for func in source_functions(generated, language)
                 if func.name == function.name]
    if not functions:
        raise PatchRefused("fonction générée cible introuvable")
    generated_function = functions[0]
    body = generated[generated_function.body_start + 1:generated_function.body_end]
    generated_locals = set(re.findall(r"\b[ct]\d+\b", generated))
    reserved = {"fn", "let", "mut", "pub", "struct", "enum", "impl", "trait",
                "type", "match", "loop", "move", "ref", "static", "self",
                "crate", "super", "where", "async", "await", "dyn", "return",
                "const", "volatile", "register", "typedef"}
    renaming = {}
    for index, (name, _ty) in enumerate(function.params):
        if not re.match(r"^[A-Za-z_]\w*$", name) or keyword.iskeyword(name) \
                or name in reserved or name in generated_locals:
            raise PatchRefused("nom de paramètre incompatible avec le code généré")
        renaming[input_names(n_inputs)[index]] = name
    return re.sub(r"\b[A-Za-z_]\w*\b",
                  lambda match: renaming.get(match.group(0), match.group(0)),
                  body)


def make_patch(source_path, result, output_path, function_name=None):
    if not source_path.lower().endswith((".c", ".rs", ".rust")):
        raise PatchRefused("le patch source doit être un fichier C ou Rust")
    if os.path.abspath(source_path) == os.path.abspath(output_path):
        raise PatchRefused("le patch ne peut pas remplacer la source")
    with open(source_path, encoding="utf-8") as handle:
        text = handle.read()
    language = "rust" if source_path.lower().endswith((".rs", ".rust")) else "c"
    functions = source_functions(text, language)
    if function_name:
        functions = [f for f in functions if f.name == function_name]
    if len(functions) != 1:
        raise PatchRefused("un seul fonction source doit être choisie")
    function = functions[0]
    if not function.expression:
        raise PatchRefused("corps source non supporté")
    if result.get("status") != "PROVED" or not result.get("lean"):
        raise PatchRefused("aucun patch sans preuve Lean effective")
    spec_cost = result.get("spec_cost")
    cost = result.get("cost")
    if not isinstance(spec_cost, int) or not isinstance(cost, int) or cost >= spec_cost:
        raise PatchRefused("aucun gain strict à patcher")
    body = _generated_body(text, language, result, function)
    gain = round(100 * (1 - cost / spec_cost)) if spec_cost else 0
    marker = (f"Aegis-bv PROVED (Lean 4, {spec_cost} -> {cost}, "
              f"gain={gain}%)")
    comment = f"/* {marker} */" if language == "c" else f"// {marker}"
    replacement = "\n" + comment + "\n" + body + "\n"
    patched = text[:function.body_start + 1] + replacement + text[function.body_end:]
    diff = "".join(difflib.unified_diff(
        text.splitlines(True), patched.splitlines(True),
        fromfile="a/" + os.path.basename(source_path),
        tofile="b/" + os.path.basename(source_path)))
    if not diff:
        raise PatchRefused("le patch est vide")
    directory = os.path.dirname(os.path.abspath(output_path)) or "."
    os.makedirs(directory, exist_ok=True)
    fd, tmp = tempfile.mkstemp(prefix=".aegis_patch_", dir=directory, text=True)
    try:
        with os.fdopen(fd, "w", encoding="utf-8") as handle:
            handle.write(diff)
        os.replace(tmp, output_path)
    except BaseException:
        if os.path.exists(tmp):
            os.unlink(tmp)
        raise
    return {"status": "PROVED", "function": function.name,
            "patch": output_path, "spec_cost": spec_cost, "cost": cost,
            "gain_pct": gain}


def _cex_values(value, n_inputs, width):
    if isinstance(value, dict):
        value = (value.get("cex") or value.get("counterexample")
                 or value.get("values") or value.get("inputs"))
    if not isinstance(value, (list, tuple)):
        return None
    if len(value) == 2 and n_inputs == 1 and isinstance(value[1], int) and value[1] == 0:
        value = value[:1]
    if len(value) < n_inputs:
        return None
    try:
        return tuple(int(v) & ((1 << width) - 1) for v in value[:n_inputs])
    except (TypeError, ValueError):
        return None


def load_cex(path, n_inputs, width):
    with open(path, encoding="utf-8") as handle:
        data = json.load(handle)
    if isinstance(data, dict) and "entries" in data:
        data = data["entries"]
    if isinstance(data, dict):
        if _cex_values(data, n_inputs, width) is not None:
            data = [data]
        else:
            values = []
            for entry in data.values():
                if isinstance(entry, dict):
                    values.append(entry)
                elif isinstance(entry, list):
                    if _cex_values(entry, n_inputs, width) is not None:
                        values.append(entry)
                    else:
                        values.extend(entry)
            data = values
    if not isinstance(data, list):
        return []
    out = []
    for item in data:
        values = _cex_values(item, n_inputs, width)
        if values is not None and values not in out:
            out.append(values)
    return out


def load_bank_cex(width, n_inputs):
    try:
        from smt_synth import load_cex_bank
    except ImportError:
        from .smt_synth import load_cex_bank
    entry = load_cex_bank().get(f"{width}:{n_inputs}", [])
    out = []
    for item in entry if isinstance(entry, list) else []:
        values = _cex_values(item, n_inputs, width)
        if values is not None and values not in out:
            out.append(values)
    return out


def suggest_assumptions(cexs, n_inputs, width=64):
    names = ["x", "y", "z", "t", "u", "v"][:n_inputs]
    suggestions = []
    seen = set()
    for index, name in enumerate(names):
        values = [cex[index] for cex in cexs if len(cex) > index]
        if not values:
            continue
        candidates = []
        if len(set(values)) == 1:
            value = values[0]
            candidates.append((f"{name} != 0x{value:x}",
                               f"exclut la valeur counterexample unique 0x{value:x}"))
        if values and all(value >= (1 << 32) for value in values):
            candidates.append((f"{name} < 0x100000000",
                               "tous les contre-exemples sont au-dessus de 32 bits"))
        for bits in (16, 8, 4, 2):
            mask = (1 << bits) - 1
            if all(value & mask for value in values):
                candidates.append((f"({name} & 0x{mask:x}) == 0",
                                   f"tous les contre-exemples violent l’alignement {bits} bits"))
        for predicate, rationale in candidates:
            key = (name, predicate)
            if key in seen:
                continue
            seen.add(key)
            suggestions.append({
                "input": name, "predicate": predicate, "rationale": rationale,
                "conditional": True,
                "c": f"__builtin_assume({predicate});",
                "rust": f"std::hint::assert_unchecked({predicate});",
                "llvm": f"; suggestion llvm.assume : {predicate}"})
    return suggestions


def _cex_report(values, n_inputs=None):
    if not isinstance(values, (list, tuple)):
        return None
    if n_inputs == 1 and len(values) == 2:
        values = values[:1]
    try:
        return [f"0x{int(v):x}" for v in values]
    except (TypeError, ValueError):
        return None


def audit_programs(before, after, lean=True):
    try:
        from .pipeline import diff_check, symbolic_equiv_ir_status
        from .ir import prog_to_lean
    except ImportError:
        from pipeline import diff_check, symbolic_equiv_ir_status
        from ir import prog_to_lean
    n_inputs = before["n_inputs"]
    if after["n_inputs"] != n_inputs:
        return {"status": "ERROR", "reason": "arity_mismatch"}
    width = before["width"]
    if after["width"] != width:
        return {"status": "ERROR", "reason": "width_mismatch"}
    try:
        cex = diff_check(after["prog"], after["consts"], before["prog"],
                         before["consts"], n_inputs, [], width)
        if cex is not None:
            counterexample = _cex_report(cex, n_inputs)
            if counterexample is None:
                return {"status": "UNKNOWN", "reason": "invalid_counterexample",
                        "oracle": "diff_check"}
            return {"status": "CEX", "counterexample": counterexample,
                    "oracle": "diff_check"}
        status, cex = symbolic_equiv_ir_status(
            after["prog"], before["prog"], after["consts"], n_inputs,
            spec_consts=before["consts"], width=width, timeout_s=30)
        if status == "SAT":
            counterexample = _cex_report(cex, n_inputs)
            if counterexample is None:
                return {"status": "UNKNOWN", "reason": "sat_without_counterexample",
                        "oracle": "bitwuzla"}
            return {"status": "CEX", "counterexample": counterexample,
                    "oracle": "bitwuzla"}
        if status in ("CRASH", "NO_SMT"):
            return {"status": "UNAVAILABLE", "reason": "smt_unavailable",
                    "oracle": "bitwuzla"}
        if status != "UNSAT":
            return {"status": status, "reason": "equivalence_indeterminate"}
        report = {"status": "SMT_VERIFIED", "oracle": "bitwuzla",
                  "lean_status": "NOT_REQUESTED"}
        if lean and shutil.which("lean"):
            try:
                from .lean_judge import certify_ex
            except ImportError:
                from lean_judge import certify_ex
            fd, path = tempfile.mkstemp(prefix="aegis_audit_", suffix=".lean")
            os.close(fd)
            try:
                target = prog_to_lean(before["prog"], before["consts"], n_inputs,
                                      width=width)
                candidate = prog_to_lean(after["prog"], after["consts"], n_inputs,
                                         width=width)
                st, info, _dt, _mode = certify_ex(
                    "audit_rewrite", target, candidate, n_inputs,
                    path=path, width=width, timeout=30)
                report["lean_status"] = st
                if st == "OK":
                    report["status"] = "PROVED"
                    report["oracle"] = "lean+bitwuzla"
                elif st == "CEX":
                    report["status"] = "CEX"
                    report["oracle"] = "lean"
                    report["counterexample"] = _cex_report(info, n_inputs)
                    if report["counterexample"] is None:
                        report["reason"] = "counterexample_unavailable"
                elif st == "NO_LEAN":
                    report["status"] = "UNKNOWN"
                    report["reason"] = "lean_unavailable"
                else:
                    report["status"] = "LEAN_FAILED"
                    report["reason"] = "lean_not_established"
                    report["detail"] = str(info)[:300]
            finally:
                if os.path.exists(path):
                    os.unlink(path)
        elif lean:
            report["lean_status"] = "NO_LEAN"
        return report
    except Exception as exc:
        return {"status": "ERROR", "reason": type(exc).__name__, "detail": str(exc)[:300]}


def audit_files(before_path, after_path, lean=True):
    try:
        before = program_from_path(before_path)
        after = program_from_path(after_path)
    except Exception as exc:
        return {"status": "ERROR", "reason": "source_parse", "detail": str(exc)[:300]}
    return audit_programs(before, after, lean=lean)


def hot_function_names(text, language=None):
    names = {f.name for f in source_functions(text, language) if f.hot}
    hot_groups = {
        match.group(1): bool(re.search(r"\bhot\b", match.group(2)))
        for match in re.finditer(
            r"attributes\s+#([\w.]+)\s*\{([^}]*)\}", text, re.S)}
    for match in re.finditer(r"\bdefine\b([^\n]*)", text):
        header = match.group(1)
        name_match = re.search(r"@([A-Za-z_.$-]+)\s*\(", header)
        if not name_match:
            continue
        groups = re.findall(r"#([\w.]+)", header)
        if re.search(r"\bhot\b", header) or any(hot_groups.get(group)
                                                for group in groups):
            names.add(name_match.group(1))
    return names


def filter_hot_blocks(blocks, skipped, text):
    names = hot_function_names(text)
    kept = []
    rejected = []
    for block in blocks:
        name = str(block.get("func", "")).lstrip("@")
        if name in names:
            kept.append(block)
        else:
            item = dict(block)
            item["reason"] = "hot_only_filtered"
            rejected.append(item)
    if not names:
        rejected = [dict(block, reason="hot_only_no_match") for block in blocks]
    return kept, list(skipped) + rejected
