"""Réduction MBA bornée, avec vérification par les oracles Aegis-bv."""

from __future__ import annotations

import os
import shutil
import tempfile

try:
    from . import frontend
    from .egraph import _spec_tree
except ImportError:
    import frontend
    from egraph import _spec_tree


def _const(tree, value, width):
    return tree[0] == "const" and tree[1] & ((1 << width) - 1) == value


def _same(left, right):
    return left == right


def _and_pair(tree):
    if tree[0] != "and":
        return None
    return tree[1], tree[2]


def _double_and(tree, width):
    if tree[0] == "shl" and _const(tree[2], 1, width):
        return _and_pair(tree[1])
    if tree[0] != "mul":
        return None
    left, right = tree[1], tree[2]
    if _const(left, 2, width):
        return _and_pair(right)
    if _const(right, 2, width):
        return _and_pair(left)
    return None


def _mba_root(tree, width):
    if tree[0] != "add":
        return None
    left, right = tree[1], tree[2]
    if left[0] == "xor":
        xor, other = left, right
    elif right[0] == "xor":
        xor, other = right, left
    else:
        return None
    doubled = _double_and(other, width)
    if doubled is None:
        return None
    a, b = xor[1], xor[2]
    c, d = doubled
    if _same(a, c) and _same(b, d) or _same(a, d) and _same(b, c):
        return ("add", a, b)
    return None


def _simplify(tree, width):
    if tree[0] in ("var", "const"):
        return tree, 0
    children = []
    count = 0
    for child in tree[1:]:
        simplified, n = _simplify(child, width)
        children.append(simplified)
        count += n
    candidate = (tree[0],) + tuple(children)
    replacement = _mba_root(candidate, width)
    if replacement is not None:
        return replacement, count + 1
    return candidate, count


def deobfuscate_program(prog, consts, n_inputs, width=64, lean=True):
    try:
        from .pipeline import diff_check, symbolic_equiv_ir_status
        from .ir import prog_to_lean
    except ImportError:
        from pipeline import diff_check, symbolic_equiv_ir_status
        from ir import prog_to_lean
    try:
        tree = _spec_tree(prog, consts, n_inputs, width)
        simplified, count = _simplify(tree, width)
        if not count:
            return {"status": "NO_MBA_PATTERN", "rewrites": 0}
        new_prog, new_consts = frontend._linearize(
            simplified, list(consts), n_inputs, width)
        cex = diff_check(new_prog, new_consts, prog, consts, n_inputs, [], width)
        if cex is not None:
            return {"status": "CEX", "rewrites": count,
                    "counterexample": [f"0x{int(v):x}" for v in cex],
                    "prog": new_prog, "consts": new_consts}
        status, cex = symbolic_equiv_ir_status(
            new_prog, prog, new_consts, n_inputs, spec_consts=consts,
            width=width, timeout_s=30)
        if status == "SAT":
            counterexample = ([f"0x{int(v):x}" for v in cex]
                              if isinstance(cex, (list, tuple)) else None)
            if counterexample is None:
                return {"status": "UNKNOWN", "rewrites": count,
                        "reason": "sat_without_counterexample",
                        "prog": new_prog, "consts": new_consts}
            return {"status": "CEX", "rewrites": count,
                    "counterexample": counterexample, "oracle": "bitwuzla",
                    "prog": new_prog, "consts": new_consts}
        if status in ("CRASH", "NO_SMT"):
            return {"status": "UNAVAILABLE", "rewrites": count,
                    "reason": "smt_unavailable", "prog": new_prog,
                    "consts": new_consts}
        if status != "UNSAT":
            return {"status": status, "rewrites": count,
                    "reason": "equivalence_indeterminate",
                    "prog": new_prog, "consts": new_consts}
        report = {"status": "SMT_VERIFIED", "rewrites": count,
                  "prog": new_prog, "consts": new_consts,
                  "oracle": "bitwuzla", "lean_status": "NOT_REQUESTED"}
        if lean and shutil.which("lean"):
            try:
                from .lean_judge import certify_ex
            except ImportError:
                from lean_judge import certify_ex
            fd, path = tempfile.mkstemp(prefix="aegis_mba_", suffix=".lean")
            os.close(fd)
            try:
                target = prog_to_lean(prog, consts, n_inputs, width=width)
                candidate = prog_to_lean(new_prog, new_consts, n_inputs, width=width)
                st, info, _dt, _mode = certify_ex(
                    "deobfuscate_mba", target, candidate, n_inputs,
                    path=path, width=width, timeout=30)
                report["lean_status"] = st
                if st == "OK":
                    report["status"] = "PROVED"
                    report["oracle"] = "lean+bitwuzla"
                elif st == "CEX":
                    report["status"] = "CEX"
                    report["oracle"] = "lean"
                    report["counterexample"] = (
                        [f"0x{int(v):x}" for v in info]
                        if isinstance(info, (list, tuple)) else None)
                    if report["counterexample"] is None:
                        report["reason"] = "counterexample_unavailable"
                elif st == "NO_LEAN":
                    report["status"] = "UNKNOWN"
                    report["reason"] = "lean_unavailable"
                else:
                    report["status"] = "LEAN_FAILED"
                    report["reason"] = "lean_not_established"
            finally:
                if os.path.exists(path):
                    os.unlink(path)
        elif lean:
            report["lean_status"] = "NO_LEAN"
        return report
    except Exception as exc:
        return {"status": "ERROR", "reason": type(exc).__name__,
                "detail": str(exc)[:300]}
