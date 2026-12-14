"""Aegis-bv 0.4.7 — Proof-Carrying Code (PCC) : pack auto-suffisant.

`--emit-pcc CHEMIN.json` emballe, après un PROVED :
  * le code optimisé (C99 / Rust émis en mémoire — None si l'émission est
    refusée par emitcode, jamais un code non prouvé) ;
  * l'IR canonique (spec + optimisé, progs/consts exploitables) ;
  * l'empreinte SHA-256 LIÉE : digest du payload canonique (JSON trié) —
    toute altération d'un octet du payload invalide le pack ;
  * la SOURCE du théorème Lean 4 certifié (artefact re-jouable tel quel) ;
  * l'audit des axiomes attendus (liste blanche stricte, zéro sorry) ;
  * la preuve polymorphe (scope ∀w) et/ou Constant-Time si applicables.

`verify_pcc_bundle` / `--verify-pcc CHEMIN.json` vérifient, fail-closed :
  1. le format (format/format_version/aegis_version) ;
  2. l'intégrité cryptographique (SHA-256 recalculé == digest) ;
  3. la cohérence théorèmes/axiomes (noms extraits de la source embarquée,
     audit #print axioms sur la sortie réelle) ;
  4. le REJEU du juge Lean 4 sur la source embarquée (run_lean — sans Lean,
     le pack n'est PAS vérifié : statut rapporté honnêtement, jamais OK).

Python stdlib pur (hashlib/json/tempfile). Aucun statut ok=True sans
rejeu Lean effectif : le pack prouve, il ne raconte pas.
"""

import hashlib
import json
import os
import re

FORMAT = "aegis-pcc"
FORMAT_VERSION = 1

_THM_RE = re.compile(r"(?:^|\n)\s*theorem\s+([A-Za-z_][A-Za-z0-9_']*)")


def _canonical(payload):
    """Sérialisation canonique (clés triées, séparateurs compacts) — la
    même fonction sert à l'émission et à la vérification : un octet du
    payload change → digest différent."""
    return json.dumps(payload, sort_keys=True, separators=(",", ":"),
                      ensure_ascii=False)


def _digest(payload):
    return hashlib.sha256(_canonical(payload).encode("utf-8")).hexdigest()


def theorem_names(lean_source):
    """Noms des théorèmes d'une source Lean (extraits, jamais déclarés)."""
    return _THM_RE.findall(lean_source or "")


def emit_pcc_bundle(out_path, *, name, status, width, n_inputs,
                    spec_prog, spec_consts, cand_prog, cand_consts,
                    lean_source, proof_mode=None, poly_proof=None,
                    ct_report=None, secret_inputs=None,
                    code_c=None, code_rust=None, cost=None, spec_cost=None,
                    seconds=None):
    """Construit, scelle (SHA-256) et écrit le pack. Retourne le dict émis.
    Lève ValueError sur toute entrée incohérente (fail-closed : un pack
    avec un statut non prouvé ou sans théorème n'est jamais émis)."""
    if status not in ("PROVED", "CACHED", "CACHED_EXHAUSTIVE"):
        raise ValueError(f"pack PCC refusé : statut non prouvé ({status!r})")
    if not lean_source or not theorem_names(lean_source):
        raise ValueError("pack PCC refusé : source de théorème Lean absente")
    from lean_judge import AXIOMS_ALLOWED
    payload = {
        "name": name, "status": status, "width": width,
        "n_inputs": n_inputs,
        "spec": {"prog": [list(p) for p in spec_prog],
                 "consts": list(spec_consts)},
        "optimized": {"prog": [list(p) for p in cand_prog],
                      "consts": list(cand_consts),
                      "cost": cost, "spec_cost": spec_cost},
        "code": {"c": code_c, "rust": code_rust},
        "theorem": {"source": lean_source,
                    "names": theorem_names(lean_source),
                    "proof_mode": proof_mode,
                    "axioms_allowed": sorted(AXIOMS_ALLOWED)},
        "secret_inputs": list(secret_inputs or []),
        **({"polymorphic": poly_proof} if poly_proof else {}),
        **({"ct": ct_report} if ct_report else {}),
        **({"seconds": seconds} if seconds is not None else {}),
    }
    bundle = {
        "format": FORMAT, "format_version": FORMAT_VERSION,
        "aegis_version": _aegis_version(),
        "payload": payload,
        "integrity": {"algorithm": "SHA-256", "digest": _digest(payload)},
    }
    if out_path is not None:
        with open(out_path, "w", encoding="utf-8") as f:
            json.dump(bundle, f, ensure_ascii=False, indent=2, sort_keys=True)
    return bundle


def _aegis_version():
    try:
        from aegis_bv import __version__
        return __version__
    except Exception:
        try:
            import __init__  # noqa: F401  (mode modules plats, PYTHONPATH)
            return __init__.__version__
        except Exception:
            return "unknown"


def verify_pcc_bundle(bundle_path, replay_lean=True):
    """Vérifie un pack PCC — {ok: bool, codes: [...], details: {...}}.

    ok=True EXIGE : format reconnu, digest intact, théorèmes présents,
    axiomes de la sortie réelle dans la liste blanche ET (replay_lean)
    rejeu Lean 4 de la source embarquée terminé OK. Sans Lean local :
    ok=False, code "lean_no_run" — le refus est la valeur par défaut."""
    codes = []
    try:
        with open(bundle_path, "r", encoding="utf-8") as f:
            bundle = json.load(f)
    except (OSError, ValueError) as exc:
        return {"ok": False, "codes": ["unreadable"],
                "details": {"error": str(exc)[:200]}}
    # 0.5.0 — enveloppe multi-packs (--compile-c, plusieurs îlots prouvés) :
    # ok SEULEMENT si chaque pack enfant est intégralement vérifié.
    if isinstance(bundle, dict) \
            and bundle.get("format") == "aegis-pcc-multi":
        packs = bundle.get("packs")
        if not isinstance(packs, list) or not packs:
            return {"ok": False, "codes": ["format"], "details": {}}
        import tempfile
        all_ok, all_codes, details = True, [], {"packs": []}
        for i, pack in enumerate(packs):
            fd, tmp = tempfile.mkstemp(prefix="aegis_pcc_m_", suffix=".json")
            os.close(fd)
            try:
                with open(tmp, "w", encoding="utf-8") as f:
                    json.dump(pack, f, ensure_ascii=False)
                rep = verify_pcc_bundle(tmp, replay_lean=replay_lean)
            finally:
                if os.path.exists(tmp):
                    os.unlink(tmp)
            details["packs"].append({
                "index": i, "ok": rep["ok"],
                "name": (rep.get("details") or {}).get("name")})
            if not rep["ok"]:
                all_ok = False
                all_codes.extend(f"pack{i}:{c}" for c in rep["codes"])
        return {"ok": all_ok, "codes": all_codes, "details": details}
    if not isinstance(bundle, dict) or bundle.get("format") != FORMAT \
            or bundle.get("format_version") != FORMAT_VERSION:
        return {"ok": False, "codes": ["format"], "details": {}}
    payload = bundle.get("payload")
    integ = bundle.get("integrity") or {}
    if not isinstance(payload, dict):
        return {"ok": False, "codes": ["format"], "details": {}}
    if integ.get("algorithm") != "SHA-256" \
            or integ.get("digest") != _digest(payload):
        return {"ok": False, "codes": ["digest_mismatch"], "details": {}}
    details = {"name": payload.get("name"), "status": payload.get("status"),
               "width": payload.get("width")}
    thm = payload.get("theorem") or {}
    source = thm.get("source") or ""
    names = theorem_names(source)
    if not names:
        return {"ok": False, "codes": ["theorem_missing"], "details": details}
    if payload.get("status") not in ("PROVED", "CACHED",
                                     "CACHED_EXHAUSTIVE"):
        codes.append("status_not_proved")
    if not replay_lean:
        return {"ok": False, "codes": codes + ["lean_no_run"],
                "details": details}
    from lean_judge import run_lean, _axiom_report, audit_axioms
    import tempfile
    fd, tmp = tempfile.mkstemp(prefix="aegis_pcc_", suffix=".lean")
    os.close(fd)
    try:
        st, info, _dt = run_lean(source, tmp,
                                 arity=int(payload.get("n_inputs") or 1),
                                 timeout=300)
    finally:
        try:
            os.remove(tmp)
        except OSError:
            pass
    details["lean_status"] = st
    if st != "OK":
        details["lean_info"] = str(info)[-600:]
        return {"ok": False, "codes": codes + [f"lean_{st}"],
                "details": details}
    ok_any, bad = audit_axioms(info)
    if not ok_any:
        codes.append("axioms")
        details["axioms"] = str(bad)[:300]
    for name in names:
        ok_thm, bad_thm = _axiom_report(info, name)
        if not ok_thm:
            codes.append(f"axioms:{name}")
            details.setdefault("axioms", str(bad_thm)[:300])
    if codes:
        return {"ok": False, "codes": codes, "details": details}
    return {"ok": True, "codes": [], "details": details}
