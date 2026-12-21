"""V21.3 chantier 13 — optimalité SCOPÉE, jamais absolue.

HONNÊTETÉ : `bv_decide` (Lean 4.28) vérifie son LRAT en interne et ne
l'exporte pas ; Bitwuzla 0.11.1 ne produit pas de LRAT. Un statut
`PROVED_OPTIMAL` appuyé sur un certificat LRAT vérifié n'est donc PAS
constructible avec l'outillage épinglé. Ce module émet :

  PROVED_OPTIMAL_IN_SPACE  — double énumération exhaustive indépendante,
                             coupes exactes, budget NON épuisé, périmètre
                             explicite (ops, coût, pool de constantes,
                             largeur, MAX_DEPTH).

et refuse tout statut plus fort. Un checker LRAT externe optionnel peut
être branché ; absent ou non concluant → aucun renforcement de statut.
"""
import json
import os
import shutil
import subprocess

SCOPE_KEYS = ("width", "cost_bound", "ops", "consts", "n_inputs", "max_depth")


def _run_exhaustive(spec, consts, n_inputs, cost_bound, node_budget,
                    threads=1, waves=False, granular=False, timeout=1800):
    import engine
    binary = engine.compile_engine()
    args = [binary,
            "--spec", ";".join(f"{p[0]}:{p[1]},{p[2]},{p[3]}" for p in spec),
            "--n-inputs", str(n_inputs),
            "--consts", ",".join(str(c) for c in consts),
            "--max-cost", str(cost_bound),
            "--node-budget", str(node_budget),
            "--dedup", "prove_minimality",
            "--tablebase", "0",
            "--waves", "1" if waves else "0",
            "--pairs", "1" if granular else "0",
            "--threads", str(threads)]
    r = subprocess.run(args, capture_output=True, text=True, timeout=timeout)
    status, consumed = "ERROR", None
    for line in (r.stdout or "").splitlines():
        if line.startswith("STATUS "):
            status = line[7:].strip()
        elif line.startswith("NODES_CONSUMED "):
            try:
                consumed = int(line.split()[1])
            except (ValueError, IndexError):
                consumed = None
    return {"status": status, "consumed": consumed, "returncode": r.returncode}


def prove_optimal_in_space(spec, consts, n_inputs, best_cost, width=64,
                           node_budget=200_000_000, timeout=1800):
    """Retourne (status, certificate|reason). Jamais PROVED_OPTIMAL."""
    if best_cost is None or best_cost <= 1:
        return "UNKNOWN", "coût trivial ou inconnu : rien à borner"
    if width != 64:
        return "UNKNOWN", "énumération exhaustive certifiée : width=64 only"
    bound = best_cost - 1
    a = _run_exhaustive(spec, consts, n_inputs, bound, node_budget,
                        threads=1, waves=False, granular=False, timeout=timeout)
    b = _run_exhaustive(spec, consts, n_inputs, bound, node_budget,
                        threads=2, waves=True, granular=True, timeout=timeout)
    for tag, r in (("pass1", a), ("pass2", b)):
        if r["status"] == "TIMEOUT":
            return "TIMEOUT", f"{tag} : timeout — optimalité NON établie"
        if r["status"] == "BUDGET_EXHAUSTED":
            return "BUDGET_EXHAUSTED", f"{tag} : budget épuisé — NON établie"
        if r["status"] != "EXHAUSTED_NO_CANDIDATE":
            return "UNKNOWN", f"{tag} : statut {r['status']} ≠ EXHAUSTED_NO_CANDIDATE"
        if r["consumed"] is None or r["consumed"] >= node_budget:
            return "BUDGET_EXHAUSTED", f"{tag} : compteur saturé"
    cert = {"kind": "EXHAUSTIVE_ENUMERATION", "scope": {
        "width": width, "cost_bound": bound,
        "ops": "ORDER_FULL (15 opérateurs, modèle Mul=5)",
        "consts": list(consts), "n_inputs": n_inputs, "max_depth": 10},
        "passes": [a, b], "lrat": None,
        "claim": "aucun programme de coût ≤ bound dans CE périmètre ; "
                 "PAS d'optimalité absolue (pool de constantes, registres "
                 "et profondeur bornés)"}
    return "PROVED_OPTIMAL_IN_SPACE", cert


def _certificate_error(path):
    try:
        with open(path, "rb") as handle:
            data = handle.read(1024 * 1024)
    except OSError as exc:
        return str(exc)
    if not data.strip():
        return "certificat vide"
    if b"\x00" in data:
        return "certificat binaire ou tronqué"
    return None


def check_lrat_external(path, checker=None, timeout=1800):
    """Vérifie un certificat LRAT/DRAT avec un checker externe fail-closed.

    ``checker`` peut être un exécutable ou une liste de commande ; pour
    ``drat-trim``, passer la formule CNF dans cette liste avant le chemin du
    certificat. Aucun résultat externe ne renforce un statut Lean.
    """
    checker = checker or shutil.which("lrat-check") or shutil.which("drat-trim")
    if checker is None or not os.path.isfile(path):
        return "NO_CHECKER", None
    command = list(checker) if isinstance(checker, (list, tuple)) else [checker]
    if not command or not all(isinstance(part, str) for part in command):
        return "NO_CHECKER", None
    name = os.path.basename(command[0]).lower()
    kind = "DRAT" if "drat" in name or path.lower().endswith(".drat") else "LRAT"
    problem = _certificate_error(path)
    if problem is not None:
        return kind + "_INVALID", problem
    try:
        result = subprocess.run(command + [path], capture_output=True,
                                text=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        return kind + "_TIMEOUT", "checker externe expiré"
    except OSError as exc:
        return kind + "_ERROR", str(exc)
    output = (result.stdout or "") + (result.stderr or "")
    if result.returncode != 0:
        return kind + "_REJECTED", output
    return kind + "_CHECKED", (result.stdout or "")[-400:]
