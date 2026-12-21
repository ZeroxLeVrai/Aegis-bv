"""Adaptateur opt-in pour un modèle de propositions local, sans preuve implicite."""

from __future__ import annotations

import json
import os
import shlex
import subprocess

try:
    from . import frontend
except ImportError:
    import frontend


_MAX_OUTPUT = 1 << 20


def _command(value):
    if not value:
        return None
    try:
        parts = shlex.split(value)
    except ValueError:
        return None
    return parts or None


def _candidate(raw, n_inputs, width):
    if isinstance(raw, dict):
        if "expr" in raw:
            raw = raw["expr"]
        elif "prog" in raw:
            prog = [tuple(inst) for inst in raw["prog"]]
            consts = list(raw.get("consts", [0, 1]))
            return prog, consts
        else:
            return None
    if isinstance(raw, str):
        prog, consts, arity = frontend.parse_expr(raw, n_inputs, width=width)
        if arity != n_inputs:
            return None
        return prog, consts
    if isinstance(raw, list):
        try:
            prog = [tuple(inst) for inst in raw]
            if prog and all(len(inst) == 5 for inst in prog):
                return prog, [0, 1]
        except (TypeError, ValueError):
            return None
    return None


def propose(spec_prog, consts, n_inputs, width=64, limit=3,
            command=None, timeout_s=5):
    try:
        from .pipeline import diff_check, symbolic_equiv_ir_status
    except ImportError:
        from pipeline import diff_check, symbolic_equiv_ir_status
    command = _command(command or os.environ.get("AEGIS_AI_COMMAND"))
    if command is None:
        return {"status": "UNAVAILABLE", "reason": "AI_COMMAND_UNSET",
                "candidates": []}
    request = {"spec": [list(inst) for inst in spec_prog],
               "consts": list(consts), "n_inputs": n_inputs, "width": width,
               "limit": limit}
    payload = json.dumps(request, separators=(",", ":")).encode()
    try:
        completed = subprocess.run(
            command, input=payload, capture_output=True, timeout=timeout_s,
            check=False)
    except (OSError, subprocess.SubprocessError) as exc:
        return {"status": "UNAVAILABLE", "reason": type(exc).__name__,
                "candidates": []}
    if completed.returncode != 0 or len(completed.stdout) > _MAX_OUTPUT:
        return {"status": "UNAVAILABLE", "reason": "model_failed",
                "returncode": completed.returncode, "candidates": []}
    try:
        document = json.loads(completed.stdout.decode("utf-8"))
        raw_candidates = (document.get("candidates", [])
                          if isinstance(document, dict) else document)
        if not isinstance(raw_candidates, list):
            return {"status": "UNAVAILABLE", "reason": "model_schema",
                    "candidates": []}
    except (ValueError, UnicodeError):
        return {"status": "UNAVAILABLE", "reason": "model_schema",
                "candidates": []}
    candidates = []
    rejected = 0
    for raw in raw_candidates[: max(0, limit) * 4]:
        try:
            parsed = _candidate(raw, n_inputs, width)
            if parsed is None:
                rejected += 1
                continue
            prog, candidate_consts = parsed
            cex = diff_check(prog, candidate_consts, spec_prog, consts,
                             n_inputs, [], width)
            if cex is not None:
                rejected += 1
                continue
            status, _cex = symbolic_equiv_ir_status(
                prog, spec_prog, candidate_consts, n_inputs,
                spec_consts=consts, width=width, timeout_s=5)
            if status == "SAT":
                rejected += 1
                continue
            candidates.append({"prog": [list(inst) for inst in prog],
                               "consts": candidate_consts,
                               "status": "CANDIDATE",
                               "proof_status": "UNPROVED",
                               "smt_status": status})
            if len(candidates) >= limit:
                break
        except Exception:
            rejected += 1
    return {"status": "OK" if candidates else "NO_VALID_CANDIDATE",
            "candidates": candidates, "rejected": rejected,
            "oracle": "candidates remain subject to full Lean certification"}
