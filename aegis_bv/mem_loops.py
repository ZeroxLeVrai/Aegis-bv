"""Déroulage certifié de boucles mémoire bornées et ``noalias``.

Le sous-ensemble est volontairement canonique : trois blocs, un compteur,
un GEP ``inbounds``, un load/store de 8 ou 32 bits et un pas pur à constante.
La borne 4..16 doit être prouvée par une garde ``len == N`` sur le chemin
transformé. Le certificat Lean représente le buffer comme un BitVec d'exactement
N éléments et prouve l'égalité entre la récurrence et le déroulage.
"""

from __future__ import annotations

import hashlib
import os
import re
import tempfile

try:
    from . import ll_ast as _ll_ast
    from . import lean_judge as _lean_judge
    from .mem_sym import _LOAD_RE, _STORE_RE
except ImportError:
    import ll_ast as _ll_ast
    import lean_judge as _lean_judge
    from mem_sym import _LOAD_RE, _STORE_RE


_MIN_ITERS = 4
_MAX_ITERS = 16
_STEP_OPS = {"add", "sub", "mul", "xor", "and", "or", "shl"}
_COMMUTATIVE = {"add", "mul", "xor", "and", "or"}


def _norm(inst):
    return re.sub(r"\s+", " ", inst.text).strip()


def _int_constant(text):
    value = re.sub(r"^([+-]?)0\s+([xX].*)$", r"\g<1>0\2", text.strip())
    try:
        return int(value, 0)
    except ValueError:
        try:
            return int(value, 10)
        except ValueError:
            return None


def _label_line(lines, func, block):
    pattern = re.compile(r"^\s*" + re.escape(block.label) + r"\s*:")
    for index in range(func.line_first - 1, func.line_last):
        if index < len(lines) and pattern.match(lines[index]):
            return index
    return None


def _branch_targets(inst):
    _cond, labels = _ll_ast._br_info(inst)
    return _cond, labels


def _parse_guard(entry, loop_label, exit_label):
    if not entry.insts or entry.insts[-1].op != "br":
        return None
    cond, labels = _branch_targets(entry.insts[-1])
    if labels and labels[0] == loop_label and len(labels) == 2 \
            and labels[1] == exit_label and cond is not None:
        if len(entry.insts) != 2:
            return None
        guard = entry.insts[0]
        match = re.fullmatch(
            r"%([\w.$]+) = icmp eq i64 %([\w.$]+) , (\d+)", _norm(guard))
        if match is None or match.group(1) != cond:
            return None
        return {"inst": guard, "param": match.group(2),
                "bound": int(match.group(3)), "cond": cond}
    if not cond and labels == [loop_label] and len(entry.insts) == 1:
        return {"inst": None, "param": None, "bound": None, "cond": None}
    return None


def _parse_step(pure, load_dst, width):
    if pure.flags or pure.op not in _STEP_OPS or pure.type.kind != "int" \
            or pure.type.size != width or len(pure.ops) != 2:
        return None
    old = "%" + load_dst
    first, second = pure.ops
    if pure.op in _COMMUTATIVE:
        if first == old:
            constant_text = second
        elif second == old:
            constant_text = first
        else:
            return None
    elif first == old:
        constant_text = second
    else:
        return None
    constant = _int_constant(constant_text)
    if constant is None:
        return None
    constant &= (1 << width) - 1
    if pure.op == "shl" and constant >= width:
        return None
    return pure.op, constant


def scan_bounded_memory_loop(func):
    """Retourne le plan canonique d'une boucle bornée, ou ``None``."""
    blocks_list = [block for block in func.blocks if block.insts]
    if len(blocks_list) != 3 or func.line_first is None \
            or func.line_last is None:
        return None
    blocks = {block.label: block for block in blocks_list}
    for loop in blocks_list:
        if len(loop.insts) < 8 or loop.insts[0].op != "phi":
            continue
        phi = loop.insts[0]
        if any(inst.op == "phi" for inst in loop.insts[1:]):
            continue
        cond, labels = _branch_targets(loop.insts[-1])
        if cond is None or len(labels) != 2 or labels[0] != loop.label:
            continue
        exit_label = labels[1]
        if exit_label not in blocks or exit_label == loop.label:
            continue
        exit_block = blocks[exit_label]
        if len(exit_block.insts) != 1 or exit_block.insts[0].op != "ret" \
                or not re.fullmatch(r"ret void", _norm(exit_block.insts[0])):
            continue
        entry = next((block for block in blocks_list
                      if block not in (loop, exit_block)), None)
        if entry is None:
            continue
        guard = _parse_guard(entry, loop.label, exit_label)
        if guard is None:
            continue
        incoming = _ll_ast._phi_incoming(phi)
        if len(incoming) != 2:
            continue
        initial = [value.strip() for value, label in incoming
                   if label == entry.label]
        advancing = [value.strip() for value, label in incoming
                     if label == loop.label]
        if initial != ["0"] or len(advancing) != 1 \
                or not advancing[0].startswith("%"):
            continue
        body = loop.insts[1:-1]
        if len(body) != 6:
            continue
        gep, load, pure, store, inc, icmp = body
        if (gep.op != "getelementptr" or load.op != "load"
                or store.op != "store" or inc.op != "add" or icmp.op != "icmp"):
            continue
        if gep.type.kind != "int" or gep.type.size not in (8, 32) \
                or gep.flags != ["inbounds"] or len(gep.ops) != 2:
            continue
        base = re.fullmatch(r"ptr %([\w.$]+)", gep.ops[0].strip())
        index = re.fullmatch(r"i64 (%[\w.$]+|-?\d+)", gep.ops[1].strip())
        if base is None or index is None \
                or base.group(1) not in func.noalias_params:
            continue
        index_text = index.group(1)
        if index_text == "%" + phi.dst:
            index_constant = None
        else:
            index_constant = _int_constant(index_text)
            if index_constant is None:
                continue
        width = gep.type.size
        load_match = _LOAD_RE.match(_norm(load))
        store_match = _STORE_RE.match(_norm(store))
        if load_match is None or store_match is None:
            continue
        if int(load_match.group(2)) != width \
                or int(store_match.group(1)) != width \
                or load_match.group(3) != gep.dst \
                or store_match.group(3) != gep.dst \
                or load_match.group(1) != load.dst:
            continue
        step = _parse_step(pure, load.dst, width)
        if step is None or store_match.group(2) != "%" + pure.dst:
            continue
        inc_match = re.fullmatch(
            r"%([\w.$]+) = add i64 %([\w.$]+) , 1", _norm(inc))
        if inc_match is None or inc_match.group(1) != inc.dst \
                or inc_match.group(2) != phi.dst \
                or advancing[0] != "%" + inc.dst:
            continue
        icmp_match = re.fullmatch(
            r"%([\w.$]+) = icmp ult i64 %([\w.$]+) , (\d+)", _norm(icmp))
        if icmp_match is None or icmp_match.group(1) != icmp.dst \
                or icmp.dst != cond:
            continue
        counter_use = icmp_match.group(2)
        bound = int(icmp_match.group(3))
        if counter_use == inc.dst:
            trip = bound
        elif counter_use == phi.dst:
            trip = bound + 1
        else:
            continue
        if not _MIN_ITERS <= trip <= _MAX_ITERS:
            continue
        if index_constant is not None and not 0 <= index_constant < trip:
            continue
        if guard["inst"] is not None and guard["bound"] != trip:
            continue
        if guard["inst"] is None and guard["bound"] is not None:
            continue
        return {
            "func": func, "entry": entry, "loop": loop, "exit": exit_block,
            "phi": phi, "gep": gep, "load": load, "pure": pure,
            "store": store, "inc": inc, "icmp": icmp, "trip": trip,
            "width": width, "buffer": base.group(1), "guard": guard,
            "index_constant": index_constant,
            "step_op": step[0], "step_const": step[1],
        }
    return None


def scan_bounded_memory_loops(text):
    try:
        module = _ll_ast.parse_module(text)
    except Exception:
        return []
    lines = text.splitlines()
    plans = []
    for func in module.functions:
        if func.line_first is not None and func.line_last is not None \
                and any("!" in line for line in
                        lines[func.line_first - 1:func.line_last]):
            continue
        plan = scan_bounded_memory_loop(func)
        if plan is not None and plan["guard"]["inst"] is not None:
            plans.append(plan)
    return plans


def _fresh(base, used):
    candidate = base
    counter = 0
    while candidate in used:
        counter += 1
        candidate = f"{base}.{counter}"
    used.add(candidate)
    return candidate


def _substitute(text, replacements):
    for name, replacement in sorted(replacements.items(),
                                    key=lambda item: -len(item[0])):
        text = re.sub(r"%(" + re.escape(name) + r")(?![\w.$])",
                      replacement, text)
    return text


def _unrolled_body(plan, new_label, used):
    func = plan["func"]
    body = [plan["gep"], plan["load"], plan["pure"], plan["store"]]
    lines = [new_label + ":"]
    for iteration in range(plan["trip"]):
        renames = {}
        for inst in body:
            if inst.dst:
                renames[inst.dst] = _fresh(f"{inst.dst}.u{iteration}", used)
        replacements = {plan["phi"].dst: str(iteration)}
        replacements.update({name: "%" + new for name, new in renames.items()})
        for inst in body:
            indent = re.match(r"^\s*", inst.text).group(0) or "  "
            if inst.dst:
                _lhs, rhs = inst.text.split("=", 1)
                rhs = _substitute(rhs, replacements)
                lines.append(f"{indent}%{renames[inst.dst]} ={rhs}")
            else:
                lines.append(indent + _substitute(inst.text, replacements))
    lines.append(f"  br label %{plan['exit'].label}")
    return lines


def rewrite_bounded_memory_function(text, plan):
    """Réécrit une fonction déjà validée par le scan, sans décision de preuve."""
    func = plan["func"]
    lines = text.splitlines(keepends=True)
    entry_index = _label_line(lines, func, plan["entry"])
    exit_index = _label_line(lines, func, plan["exit"])
    if entry_index is None or exit_index is None or entry_index >= exit_index:
        return text
    used = set(re.findall(r"%([\w.$]+)", text))
    digest = hashlib.sha256(f"{func.name}:{func.line_first}".encode()).hexdigest()[:8]
    new_label = _fresh(f"aegis_unrolled_{digest}", used)
    entry_end = _label_line(lines, func, plan["loop"])
    if entry_end is None or entry_end <= entry_index:
        return text
    entry_lines = lines[entry_index:entry_end]
    entry_lines = [line.replace(f"label %{plan['loop'].label}",
                                f"label %{new_label}") for line in entry_lines]
    body_lines = _unrolled_body(plan, new_label, used)
    replacement = entry_lines + [line + "\n" for line in body_lines]
    lines[entry_index:exit_index] = replacement
    return "".join(lines)


def _lean_lit(value, width):
    return f"(0x{value:x} : BitVec {width})"


def _lean_step(op, constant, width, old):
    if op == "shl":
        return f"({old} <<< {constant})"
    symbol = {"add": "+", "sub": "-", "mul": "*", "xor": "^^^",
              "and": "&&&", "or": "|||"}[op]
    return f"({old} {symbol} {_lean_lit(constant, width)})"


def _put_def(name, total, width, index):
    low = index * width
    high = total - low - width
    parts = []
    if high:
        parts.append(f"BitVec.extractLsb' {low + width} {high} buf")
    parts.append("v")
    if low:
        parts.append(f"BitVec.extractLsb' 0 {low} buf")
    return f"def {name} (buf : BitVec {total}) (v : BitVec {width}) : BitVec {total} :=\n  " + " ++ ".join(parts) + "\n"


def bounded_loop_lean(plan, include_header=True):
    """Génère le certificat d'égalité entre récurrence et déroulage borné."""
    digest = hashlib.sha256(
        f"{plan['func'].name}:{plan['func'].line_first}:{plan['trip']}".encode()
    ).hexdigest()[:12]
    p = f"aegis_mem_{digest}_"
    width = plan["width"]
    trip = plan["trip"]
    total = width * trip
    op = plan["step_op"]
    constant = plan["step_const"]
    index_constant = plan.get("index_constant")
    access_indices = ([index_constant] * trip if index_constant is not None
                      else list(range(trip)))
    step_offset = (f"{index_constant} * {width}" if index_constant is not None
                   else f"i * {width}")
    names = [p + "ok"]
    chunks = [_lean_judge.LEAN_HEADER] if include_header else []
    chunks.append(f"""def {p}read (buf : BitVec {total}) (offset : Nat) : BitVec {width} :=
  BitVec.extractLsb' offset {width} buf
def {p}write (buf : BitVec {total}) (offset : Nat) (v : BitVec {width}) : BitVec {total} :=
  let mask : BitVec {total} := BitVec.zeroExtend {total} ({_lean_lit((1 << width) - 1, width)}) <<< offset
  (buf &&& ~~~mask) ||| (BitVec.zeroExtend {total} v <<< offset)
def {p}step (buf : BitVec {total}) (i : Nat) : BitVec {total} :=
  let old := {p}read buf ({step_offset})
  {p}write buf ({step_offset}) {_lean_step(op, constant, width, 'old')}
def {p}loop (buf : BitVec {total}) : Nat → BitVec {total}
  | 0 => buf
  | n + 1 => {p}step ({p}loop buf n) n
""")
    for index in range(trip):
        chunks.append(_put_def(f"{p}put{index}", total, width, index))
    lines = [f"def {p}unroll (buf : BitVec {total}) : BitVec {total} :="]
    previous = "buf"
    for index in range(trip):
        old = f"old{index}"
        new = f"b{index + 1}"
        access_index = access_indices[index]
        lines.append(f"  let {old} := {p}read {previous} ({access_index} * {width})")
        lines.append(f"  let {new} := {p}put{access_index} {previous} "
                     f"({_lean_step(op, constant, width, old)})")
        previous = new
    lines.append(f"  {previous}")
    chunks.append("\n".join(lines) + "\n")
    simp_names = [f"{p}unroll", f"{p}loop", f"{p}step", f"{p}read", f"{p}write"]
    simp_names += [f"{p}put{index}" for index in range(trip)]
    chunks.append(
        f"theorem {p}ok (buf : BitVec {total}) : {p}unroll buf = "
        f"{p}loop buf {trip} := by\n"
        f"  simp [{', '.join(simp_names)}] <;> bv_decide\n"
        f"#print axioms {p}ok\n")
    return "\n".join(chunks), names, p


def _certify(code, names, certifier):
    if certifier is False:
        return {name: ("SKIPPED", "certification désactivée", 0.0)
                for name in names}
    if certifier is not None:
        return certifier(code, names)
    fd, path = tempfile.mkstemp(prefix="aegis_mem_loop_", suffix=".lean")
    os.close(fd)
    try:
        return _lean_judge._run_batch_lean(
            code, path, 300, names,
            env={**os.environ, **_lean_judge._repo_lean_env()})
    finally:
        if os.path.exists(path):
            os.remove(path)


def bounded_memory_pass(text, certifier=None, verbose=False):
    """Déroule les boucles gardées dont le certificat Lean est entièrement OK."""
    report = {"status": "SKIPPED", "unrolled": 0, "proofs": {}}
    try:
        plans = scan_bounded_memory_loops(text)
    except Exception as exc:
        report.update(status="PARSE_ERROR", error=type(exc).__name__)
        return text, report
    report["candidates"] = len(plans)
    if not plans:
        return text, report
    try:
        certificates = [bounded_loop_lean(plan, include_header=index == 0)
                        for index, plan in enumerate(plans)]
        code = "\n".join(item[0] for item in certificates)
        names = [name for _code, item_names, _p in certificates
                 for name in item_names]
        if len(names) != len(set(names)):
            raise ValueError("théorèmes mémoire dupliqués")
        results = _certify(code, names, certifier)
    except Exception as exc:
        report.update(status="ERROR", error=type(exc).__name__)
        return text, report
    report["proofs"] = {name: value[0] for name, value in results.items()}
    bad = [name for name in names if results.get(name, ("FAIL",))[0] != "OK"]
    if bad:
        report["status"] = results.get(bad[0], ("FAIL",))[0]
        return text, report
    new_text = text
    try:
        for plan in sorted(plans, key=lambda p: p["func"].line_first,
                           reverse=True):
            new_text = rewrite_bounded_memory_function(new_text, plan)
        _ll_ast.parse_module(new_text)
    except Exception:
        report["status"] = "VERIFY_FAIL"
        return text, report
    if new_text == text:
        return text, report
    report.update(status="OK", unrolled=len(plans))
    if verbose:
        print(f"  ▶ boucles mémoire bornées déroulées : {len(plans)}")
    return new_text, report


__all__ = ["scan_bounded_memory_loops", "rewrite_bounded_memory_function",
           "bounded_loop_lean", "bounded_memory_pass"]
