"""V13 — Cache persistant content-addressed (chantier 3).

Remplace V12_SKIP_STAGES / HINTS_IR (raccourcis codés en dur par nom de
benchmark) : l'index est le SHA-256 de l'expression canonique de la spec.
Une entrée ne contient QUE des résultats déjà certifiés Lean ; un hit rejoue
la preuve Lean (<1s) — si elle échoue, l'entrée est invalidée. Une expression
inédite suit le pipeline complet et honnête, cache vide ou pas.

Variable d'environnement V13_CACHE : chemin du JSON (CI → chemin temporaire
neuf pour prouver la découverte from scratch).
"""

import hashlib
import json
import os
import tempfile

from ir import SHIFTS, SELECT, shift_amt, op_cost


def _cache_path():
    return os.environ.get("V13_CACHE",
                          os.path.join(os.path.dirname(os.path.abspath(__file__)),
                                       ".cache", "verified_cache.json"))


def canon_ir(prog, consts, n_inputs):
    """Sérialisation canonique d'un programme IR (source de l'empreinte)."""
    parts = [f"arity={n_inputs}", "consts=" + ",".join(str(c & ((1 << 64) - 1)) for c in consts)]
    for p in prog:
        op, r1, r2, r3 = p[0], p[1], p[2], p[3]
        amt = shift_amt(p, consts, n_inputs) if op in SHIFTS else 0
        parts.append(f"{op}:{r1},{r2},{r3},{amt}")
    return ";".join(parts)


def fingerprint(prog, consts, n_inputs):
    return hashlib.sha256(canon_ir(prog, consts, n_inputs).encode()).hexdigest()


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


def lookup(fp, spec_lean, cand_lean_of_entry, arity, verify_fn):
    """Retourne l'entrée si le hit re-passe la preuve Lean, sinon None.

    verify_fn(lean_code, path, arity) → (status, info, dt) : rejoue le
    théorème stocké — un hit n'est JAMAIS cru sur parole (OptiSat)."""
    data = _load()
    entry = data.get(fp)
    if not entry:
        return None
    code = entry.get("lean")
    if not code:
        return None
    path = os.path.join(tempfile.gettempdir(), f"v13_cache_{fp[:12]}.lean")
    status, _info, dt = verify_fn(code, path, arity)
    if status != "OK":
        data.pop(fp, None)
        _store(data)
        return None
    entry["replay_s"] = round(dt, 2)
    return entry


def store(fp, entry):
    data = _load()
    data[fp] = entry
    _store(data)


def clear():
    path = _cache_path()
    try:
        os.remove(path)
    except OSError:
        pass


def stats():
    return {"entries": len(_load()), "path": _cache_path()}
