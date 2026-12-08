"""Aegis-bv V17 — Cache persistant content-addressed, multi-largeur, thread-safe.

Une entrée ne contient QUE des résultats déjà certifiés Lean ; un hit rejoue
la preuve reconstruite depuis (prog, consts, width) — jamais le texte stocké
aveuglément (lean_sha). Versions de sémantique / modèle de coût indexées.
Le chemin width=64 produit une sérialisation canonique IDENTIQUE à la V13.

V16 : verrou réentrant autour des lectures-modifications-écritures.
V17 : `_invalidate` RECHARGE le JSON frais sous verrou (l'ancien reject()
écrivait un snapshot périmé → pouvait écraser un store concurrent).
"""

import hashlib
import json
import os
import tempfile
import threading

from ir import (ICMPS, MASK, OPS, SHIFTS, SELECT, SIMD_OPS, mask_for,
                shift_amt, op_cost, prog_cost, prog_to_lean)

IR_SEMANTICS_VERSION = "v15-ir-sem-2"
COST_MODEL_VERSION = "v13-unit-mul5-v1"

_IO_LOCK = threading.RLock()


def _cache_path():
    return os.environ.get("V13_CACHE",
                          os.path.join(os.path.dirname(os.path.abspath(__file__)),
                                       ".cache", "verified_cache.json"))


def canon_ir(prog, consts, n_inputs, width=64):
    """Sérialisation canonique (source de l'empreinte). width=64 : texte
    strictement identique à la V13 (les caches existants restent valides)."""
    m = mask_for(width)
    parts = [f"arity={n_inputs}",
             "consts=" + ",".join(str(c & m) for c in consts)]
    for p in prog:
        op, r1, r2, r3 = p[0], p[1], p[2], p[3]
        amt = shift_amt(p, consts, n_inputs, width) \
            if op in SHIFTS or op == "vshl32" else 0
        parts.append(f"{op}:{r1},{r2},{r3},{amt}")
    text = ";".join(parts)
    if width != 64:
        text += f"|width={width}"
    return text


def fingerprint(prog, consts, n_inputs, width=64):
    return hashlib.sha256(canon_ir(prog, consts, n_inputs, width).encode()).hexdigest()


def _validate_prog(prog, consts, n_inputs, width=64):
    """Structure IR valide : op connu, registres bornés, shifts cohérents,
    SIMD réservé à width=128 avec quantités/masques constants."""
    if not isinstance(prog, list) or not prog:
        return False
    n_base = n_inputs + len(consts)
    n_total = n_base + len(prog)
    for i, p in enumerate(prog):
        if not isinstance(p, (list, tuple)) or len(p) < 4:
            return False
        op, r1, r2, r3 = p[0], p[1], p[2], p[3]
        if op not in OPS:
            return False
        for r in (r1, r2, r3):
            if not isinstance(r, int) or not 0 <= r < n_total:
                return False
        if op in SIMD_OPS and width != 128:
            return False
        if op in SHIFTS and not (n_inputs <= r2 < n_base):
            return False
        if op in ("vshl32", "vpshufb") and not (n_inputs <= r2 < n_base):
            return False
        if op in ICMPS and r1 == r2:
            return False
        if op == SELECT and r2 == r3:
            return False
        if op == "vxor128" and r1 == r2:
            return False
    return True


def _load():
    path = _cache_path()
    try:
        with open(path) as f:
            data = json.load(f)
        if isinstance(data, dict):
            return data
    except (OSError, ValueError):
        pass
    return {}


def _store(data):
    path = _cache_path()
    os.makedirs(os.path.dirname(path) or ".", exist_ok=True)
    fd, tmp = tempfile.mkstemp(dir=os.path.dirname(path) or ".")
    try:
        with os.fdopen(fd, "w") as f:
            json.dump(data, f, indent=1, sort_keys=True)
        os.replace(tmp, path)
    except OSError:
        try:
            os.remove(tmp)
        except OSError:
            pass


def _invalidate(fp):
    # V17 : recharge frais sous verrou (pas de snapshot périmé).
    with _IO_LOCK:
        data = _load()
        data.pop(fp, None)
        _store(data)


def build_entry(name, spec_prog, spec_consts, cand_prog, cand_consts, n_inputs,
                lean_code, cost=None, width=64):
    """Entrée complète et auto-liée (à appeler UNIQUEMENT sur preuve Lean OK)."""
    return {
        "name": name,
        "prog": [list(p) for p in cand_prog],
        "consts": list(cand_consts),
        "cost": cost if cost is not None else prog_cost(cand_prog),
        "lean": lean_code,
        "lean_sha": hashlib.sha256(lean_code.encode()).hexdigest(),
        "ir_semantics_version": IR_SEMANTICS_VERSION,
        "cost_model_version": COST_MODEL_VERSION,
        "proof_status": "LEAN_OK",
        "n_inputs": n_inputs,
        "width": width,
        "spec_prog": [list(p) for p in spec_prog],
        "spec_consts": list(spec_consts),
    }


def lookup(fp, name, spec_prog, spec_consts, n_inputs, verify_fn):
    """Retourne l'entrée si TOUT est cohérent et que la preuve re-passe,
    sinon None (entrée invalidée). La preuve rejouée est RECONSTRUITE."""
    with _IO_LOCK:
        data = _load()
    entry = data.get(fp)
    if not entry:
        return None

    def reject():
        _invalidate(fp)
        return None

    if (entry.get("ir_semantics_version") != IR_SEMANTICS_VERSION
            or entry.get("cost_model_version") != COST_MODEL_VERSION):
        return reject()

    prog = entry.get("prog")
    consts = entry.get("consts")
    width = entry.get("width", 64)
    if not isinstance(prog, list) or not isinstance(consts, list):
        return reject()
    if width not in (8, 16, 32, 64, 128):
        return reject()
    m = mask_for(width)
    if not all(isinstance(c, int) and 0 <= c <= m for c in consts):
        return reject()
    if not _validate_prog([tuple(p) for p in prog], consts,
                          entry.get("n_inputs", n_inputs), width):
        return reject()

    actual_cost = prog_cost([tuple(p) for p in prog])
    if entry.get("cost") != actual_cost:
        return reject()

    cand_prog = [tuple(p) for p in prog]
    cand_consts = list(consts)
    try:
        from lean_judge import build_lean
        targ = prog_to_lean([tuple(p) for p in entry["spec_prog"]],
                            entry["spec_consts"], n_inputs, None, width) \
            if entry.get("spec_prog") \
            else prog_to_lean(cand_prog, cand_consts, n_inputs, None, width)
        cand = prog_to_lean(cand_prog, cand_consts, n_inputs, None, width)
        rebuilt = build_lean(entry.get("name", "v13"), targ, cand, n_inputs,
                             width=width)
    except Exception:
        return reject()
    if hashlib.sha256(rebuilt.encode()).hexdigest() != entry.get("lean_sha"):
        return reject()

    path = os.path.join(tempfile.gettempdir(), f"v13_cache_{fp[:12]}.lean")
    status, _info, dt = verify_fn(rebuilt, path, n_inputs)
    if status != "OK":
        return reject()
    entry["lean"] = rebuilt
    entry["replay_s"] = round(dt, 2)
    return entry


def store(fp, entry):
    with _IO_LOCK:
        data = _load()
        if "ir_semantics_version" not in entry:
            entry = dict(entry, ir_semantics_version=IR_SEMANTICS_VERSION,
                         cost_model_version=COST_MODEL_VERSION,
                         lean_sha=hashlib.sha256(entry.get("lean", "").encode()).hexdigest(),
                         proof_status=entry.get("proof_status", "LEAN_OK"),
                         width=entry.get("width", 64))
        data[fp] = entry
        _store(data)


def clear():
    with _IO_LOCK:
        path = _cache_path()
        try:
            os.remove(path)
        except OSError:
            pass


def stats():
    return {"entries": len(_load()), "path": _cache_path()}
