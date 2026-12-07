"""V13 — Cache persistant content-addressed (chantier 3).

Remplace V12_SKIP_STAGES / HINTS_IR (raccourcis codés en dur par nom de
benchmark) : l'index est le SHA-256 de l'expression canonique de la spec.
Une entrée ne contient QUE des résultats déjà certifiés Lean ; un hit rejoue
la preuve Lean (<1s) — si elle échoue, l'entrée est invalidée. Une expression
inédite suit le pipeline complet et honnête, cache vide ou pas.

V13.2 — la preuve stockée est LIÉE à la paire (prog, consts) :
  - validation structurelle de chaque instruction (op, registres, arité) ;
  - coût recalculé (prog_cost) et comparé au champ `cost` ;
  - le texte Lean est RECONSTRUIT depuis la paire (prog, consts) + spec
    et son empreinte SHA-256 est comparée à `lean_sha` stockée ;
  - CE texte reconstruit est rejoué, jamais le texte stocké aveuglément ;
  - versions `ir_semantics_version` / `cost_model_version` indexées :
    toute incohérence invalide l'entrée et relance la recherche.

Variable d'environnement V13_CACHE : chemin du JSON (CI → chemin temporaire
neuf pour prouver la découverte from scratch).
"""

import hashlib
import json
import os
import tempfile

from ir import (ICMPS, MASK, OPS, SHIFTS, SELECT, shift_amt, op_cost,
                prog_cost, prog_to_lean)

IR_SEMANTICS_VERSION = "v13-ir-sem-1"
COST_MODEL_VERSION = "v13-unit-mul5-v1"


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


def _validate_prog(prog, consts, n_inputs):
    """Structure IR valide : op connu, registres bornés, shifts cohérents."""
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
        if op in SHIFTS and not (n_inputs <= r2 < n_base):
            return False
        if op in ICMPS and r1 == r2:
            return False
        if op == SELECT and r2 == r3:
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


def _invalidate(data, fp):
    data.pop(fp, None)
    _store(data)


def build_entry(name, spec_prog, spec_consts, cand_prog, cand_consts, n_inputs,
                lean_code, cost=None):
    """Construit une entrée complète et auto-liée (à appeler UNIQUEMENT sur
    une preuve Lean OK)."""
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
        "spec_prog": [list(p) for p in spec_prog],
        "spec_consts": list(spec_consts),
    }


def lookup(fp, name, spec_prog, spec_consts, n_inputs, verify_fn):
    """Retourne l'entrée si TOUT est cohérent et que la preuve re-passe,
    sinon None (entrée invalidée).

    V13.2 : la preuve rejouée est reconstruite depuis la paire (prog, consts)
    de l'entrée — un texte Lean stocké qui ne décrit pas la paire adjacente
    est détecté via lean_sha et invalidé, jamais cru sur parole.
    """
    data = _load()
    entry = data.get(fp)
    if not entry:
        return None

    def reject():
        _invalidate(data, fp)
        return None

    # 1. Versions de sémantique / cost model
    if (entry.get("ir_semantics_version") != IR_SEMANTICS_VERSION
            or entry.get("cost_model_version") != COST_MODEL_VERSION):
        return reject()

    # 2. Structure du programme et des constantes
    prog = entry.get("prog")
    consts = entry.get("consts")
    if not isinstance(prog, list) or not isinstance(consts, list):
        return reject()
    if not all(isinstance(c, int) and 0 <= c <= ((1 << 64) - 1) for c in consts):
        return reject()
    if not _validate_prog([tuple(p) for p in prog], consts, entry.get("n_inputs", n_inputs)):
        return reject()

    # 3. Coût recalculé == coût annoncé
    actual_cost = prog_cost([tuple(p) for p in prog])
    if entry.get("cost") != actual_cost:
        return reject()

    # 4. La preuve stockée décrit-elle bien CETTE paire (spec, prog, consts) ?
    cand_prog = [tuple(p) for p in prog]
    cand_consts = list(consts)
    rebuilt = None
    try:
        from lean_judge import build_lean
        targ = prog_to_lean([tuple(p) for p in entry["spec_prog"]],
                            entry["spec_consts"], n_inputs) if entry.get("spec_prog") \
            else prog_to_lean(cand_prog, cand_consts, n_inputs)
        cand = prog_to_lean(cand_prog, cand_consts, n_inputs)
        rebuilt = build_lean(entry.get("name", "v13"), targ, cand, n_inputs)
    except Exception:
        return reject()
    if hashlib.sha256(rebuilt.encode()).hexdigest() != entry.get("lean_sha"):
        return reject()

    # 5. Rejouer la preuve reconstruite — un hit n'est JAMAIS cru sur parole.
    path = os.path.join(tempfile.gettempdir(), f"v13_cache_{fp[:12]}.lean")
    status, _info, dt = verify_fn(rebuilt, path, n_inputs)
    if status != "OK":
        return reject()
    entry["lean"] = rebuilt
    entry["replay_s"] = round(dt, 2)
    return entry


def store(fp, entry):
    data = _load()
    if "ir_semantics_version" not in entry:
        entry = dict(entry, ir_semantics_version=IR_SEMANTICS_VERSION,
                     cost_model_version=COST_MODEL_VERSION,
                     lean_sha=hashlib.sha256(entry.get("lean", "").encode()).hexdigest(),
                     proof_status=entry.get("proof_status", "LEAN_OK"))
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
