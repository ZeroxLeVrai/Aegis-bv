"""Aegis-bv — diagnostiqueur d'échec actionnable (statuts FAILED).

HONNÊTETÉ : un diagnostic ne change JAMAIS le statut (`FAILED` reste
`FAILED`), n'affaiblit aucun oracle et ne prétend jamais prouver
l'optimalité. Codes produits (clé `code`, toujours en ANGLAIS, non
traduite — c'est une donnée machine, comme les statuts) :

  TRIVIAL_COST          — la spec coûte ≤ 1 : déjà à coût minimal (une
                          seule instruction unitaire).
  PROVED_UNSAT_IN_SPACE — Rust (`EXHAUSTED_NO_CANDIDATE`) ou Bitwuzla
                          (`UNSAT` / `NO_CANDIDATE` sans timeout) a épuisé
                          TOUT l'espace de coût < spec_cost :
                          mathématiquement impossible avec les constantes
                          et opérateurs actuels (un autre jeu de constantes
                          peut rester possible).
  MISSING_MAGIC_CONST   — la spec utilise une constante non triviale
                          (> 1, ou mul par une constante) alors que
                          `free_consts == 0` : la synthèse SMT ne peut pas
                          inventer la constante magique nécessaire.
  PROOF_TOO_DEEP        — un candidat a été trouvé mais le KERNEL Lean a
                          rejeté le terme de preuve (« deep recursion
                          detected ») : échec de PREUVE, pas de synthèse.
  PROOF_NOT_ATTEMPTED   — un candidat constdiv a atteint l'étage de preuve
                          mais Lean n'a jamais été invoqué (échec silencieux
                          en amont — à ne jamais laisser passer sans code).
  BUDGET_OR_TIMEOUT     — budget de nœuds ou temps atteint : recherche
                          INCOMPLÈTE — ce n'est PAS une preuve
                          d'impossibilité.
"""

TRIVIAL_COST = "TRIVIAL_COST"
PROVED_UNSAT_IN_SPACE = "PROVED_UNSAT_IN_SPACE"
MISSING_MAGIC_CONST = "MISSING_MAGIC_CONST"
PROOF_TOO_DEEP = "PROOF_TOO_DEEP"
PROOF_NOT_ATTEMPTED = "PROOF_NOT_ATTEMPTED"
BUDGET_OR_TIMEOUT = "BUDGET_OR_TIMEOUT"

_RUST_EXHAUSTED = ("EXHAUSTED_NO_CANDIDATE",)
_RUST_BUDGET = ("BUDGET_EXHAUSTED", "TIMEOUT", "RESOURCE_LIMIT")
_SMT_EXHAUSTED = ("UNSAT", "NO_CANDIDATE")
_SMT_BUDGET = ("TIMEOUT", "UNKNOWN")


def _is_proof_too_deep(lean_info):
    """P0.3 : détecte le rejet KERNEL (« deep recursion detected » / message
    tagué (kernel)) — le kernel n'interprète PAS maxRecDepth, c'est la
    profondeur du terme de preuve lui-même qui est refusée."""
    low = (lean_info or "").lower()
    return "deep recursion" in low or "(kernel)" in low


def _uses_magic_const(spec_prog, consts, n_inputs):
    """Vrai si la spec dépend d'une constante non triviale (> 1) ou d'un
    `mul` par une constante — cas où `--free-consts` débloque la synthèse."""
    n_base = n_inputs + len(consts)
    for p in spec_prog:
        try:
            op, r1, r2 = p[0], p[1], p[2]
        except (IndexError, TypeError):
            continue
        if op == "mul" and (r1 >= n_base or r2 >= n_base):
            return True
        if op in ("shl", "shr", "sar", "lshr", "ashr", "rol", "ror", "vshl32"):
            # montant de décalage : usage ordinaire, pas une constante magique
            continue
        for r in (r1, r2):
            if n_inputs <= r < n_base and consts[r - n_inputs] > 1:
                return True
    return False


def diagnose_failure(spec_prog, consts, n_inputs, width, max_cost, free_consts,
                     stage_stats):
    """Diagnostique un échec FAILED et retourne un dict actionnable :

        {"code": <str|None>, "hint_key": <str|None>, "params": {...},
         "suggestion": <fragment CLI|None>}

    Le dict est traduit côté UI via `tr(diag["hint_key"], **diag["params"])`.
    Aucune exception ne remonte (contrat strict) : en cas de doute ou
    d'entrée inattendue, code=None (pas de diagnostic affiché) — un
    diagnostic faux serait pire qu'absent.
    """
    try:
        return _diagnose_failure(spec_prog, consts, n_inputs, width, max_cost,
                                 free_consts, stage_stats)
    except Exception:
        return {"code": None, "hint_key": None, "params": {},
                "suggestion": None}


def _diagnose_failure(spec_prog, consts, n_inputs, width, max_cost, free_consts,
                      stage_stats):
    st = dict(stage_stats or {})
    try:
        from ir import prog_cost
        spec_cost = prog_cost(spec_prog)
    except Exception:
        spec_cost = None

    # 1. Déjà minimal : une seule instruction unitaire.
    if spec_cost is not None and spec_cost <= 1:
        return {"code": TRIVIAL_COST, "hint_key": "diagnose.trivial_cost",
                "params": {}, "suggestion": None}

    rust_status = st.get("rust_status")
    smt_status = st.get("smt_status")
    smt_exhausted = (smt_status in _SMT_EXHAUSTED
                     and not st.get("fast_skipped")
                     and not st.get("sketch"))
    rust_exhausted = rust_status in _RUST_EXHAUSTED

    # 2. Espace < spec_cost entièrement épuisé (sans timeout ni esquisse).
    if rust_exhausted or smt_exhausted:
        fc = 2 if free_consts >= 1 else 1
        return {"code": PROVED_UNSAT_IN_SPACE,
                "hint_key": "diagnose.proved_unsat_in_space",
                "params": {"free": fc},
                "suggestion": f"--free-consts {fc}"}

    # 2b. Preuve constdiv : trop profonde pour le kernel, ou jamais tentée
    # (P0.3). PRIORITAIRE sur MISSING_MAGIC_CONST : dans les 4 cas constatés
    # (udiv x/7, widths 8-64), la constante magique existe déjà (candidat
    # coût 9 trouvé) — le vrai problème est côté preuve Lean, et suggérer
    # `--free-consts 1` ne résout rien.
    lean_status = st.get("lean_status")
    lean_info = st.get("lean_info")
    if st.get("constdiv_found") and lean_status in ("FAIL", "TIMEOUT") \
            and _is_proof_too_deep(lean_info):
        mode = st.get("proof_mode")
        if mode in ("split", "bv"):
            # l'escalade a déjà tenté les modes profonds : garder le .lean
            # pour l'analyse du terme rejeté par le kernel.
            return {"code": PROOF_TOO_DEEP, "hint_key": "diagnose.proof_too_deep",
                    "params": {"width": width, "mode": mode},
                    "suggestion": "--keep-lean-files"}
        return {"code": PROOF_TOO_DEEP, "hint_key": "diagnose.proof_too_deep",
                "params": {"width": width, "mode": mode or "nat"},
                "suggestion": "--proof-mode split"}

    if st.get("constdiv_found") and lean_status is None:
        return {"code": PROOF_NOT_ATTEMPTED,
                "hint_key": "diagnose.proof_not_attempted",
                "params": {"width": width},
                "suggestion": "--proof-mode bv"}

    # 3. Constante magique manquante (free_consts == 0). JAMAIS sur une spec
    # udiv/urem : ces specs sont traitées par l'étage constdiv (nombres
    # magiques) — `--free-consts 1` n'y changerait rien (P0.3).
    _has_div = any(p[0] in ("udiv", "urem") for p in spec_prog
                   if isinstance(p, (list, tuple)) and p)
    if (not free_consts and not _has_div
            and _uses_magic_const(spec_prog, consts, n_inputs)):
        return {"code": MISSING_MAGIC_CONST,
                "hint_key": "diagnose.missing_magic_const",
                "params": {}, "suggestion": "--free-consts 1"}

    # 4. Budget/timeout : recherche incomplète (PAS une impossibilité).
    if rust_status in _RUST_BUDGET or smt_status in _SMT_BUDGET:
        return {"code": BUDGET_OR_TIMEOUT,
                "hint_key": "diagnose.budget_or_timeout",
                "params": {}, "suggestion": "--exhaustive"}

    return {"code": None, "hint_key": None, "params": {}, "suggestion": None}
