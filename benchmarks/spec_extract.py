#!/usr/bin/env python3
"""0.5.5 — Extracteur SPEC acyclique : mesurer HONNÊTEMENT la couverture
du frontend Aegis-bv sur un corpus LLVM réel (ex. SPEC CPU 2017 compilé
`clang -S -emit-llvm`, ou tout arbre de .ll).

Périmètre fail-closed (inchangé, refus explicites) :
  * subset ACYCLIQUE seulement — toute boucle (back-edge) est rejetée ;
  * `load`/`store`/`alloca`/atomiques restent rejetés (mémoire non
    modélisée) — une fonction SPEC qui lit un tableau échoue, et le
    rapport le dit ;
  * `gep` (0.5.3) et `br`/`phi` en diamants acycliques (0.5.3) passent ;
  * `icmp` complet (10 prédicats, 0.5.4) — les `!=` passent ;
  * les rejets sont AFFICHÉS avec leur raison, jamais masqués.

Usage :
    python3 benchmarks/spec_extract.py RÉP_LL
            [--json benchmarks/spec_acyclic.json]
            [--md docs/spec_acyclic.md]
            [--prove]          # lance le pipeline complet (oracles + Lean)
            [--profile P]      # profil de ressources (défaut balanced)
            [--limit N]

Sans `--prove` : classification frontend seule (rapide, aucun oracle,
aucune preuve — statuts honnêtes, pas de « PROVED »). Avec `--prove` :
chaque bloc pur passe par `pipeline.optimize` (egraph → Rust → SMT →
Lean selon disponibilité) et le tableau porte cost spec → cost.
`--jobs N` parallélise les preuves sur N processus (ordre préservé) ;
`--cache` opt-in réutilise le cache — le lookup rejoue TOUJOURS la
preuve Lean, jamais de livrable cru.

Sorties : JSON machine + Markdown lisible. Par défaut, classification
et preuves repartent de zéro à chaque exécution ; `--cache` opt-in
réutilise les preuves (replay Lean au lookup).

0.5.8 — rapidité et usage ciblé :
  * DÉDUPLICATION des blocs identiques (défaut, `--no-dedup` pour
    désactiver) : deux blocs de même (prog, consts, n_inputs) produisent
    le MÊME théorème d'équivalence — un seul passage pipeline par contenu
    unique, résultat répliqué sur chaque occurrence. Le statut répliqué
    est celui de la preuve RÉELLE du contenu identique : jamais un
    statut inventé, aucun refus masqué. Sur un corpus réel (inlining,
    helpers répétés) c'est le principal gain de temps.
  * `--jobs auto` : N = nb de CPU (plafonné à 8).
  * `--functions f1,f2` : traite seulement ces fonctions (usage
    itératif — recompilez, re-scannez, re-prouvez juste la cible).
"""
import argparse
import json
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
for _p in (ROOT, os.path.join(ROOT, "aegis_bv")):
    if _p not in sys.path:
        sys.path.insert(0, _p)

REASON_ORDER = ("boucle", "mémoire", "appel", "largeur", "frontend")


def _line_of(text, offset):
    return text.count("\n", 0, offset) + 1


def _back_edge(body):
    """True si le corps contient un back-edge (boucle) : un `br` vers un
    label DÉFINI avant ou à la ligne du branchement."""
    label_lines = {}
    for i, ln in enumerate(body.splitlines()):
        m = re.match(r"\s*([\w.$-]+):", ln)
        if m:
            label_lines.setdefault(m.group(1), i)
    for i, ln in enumerate(body.splitlines()):
        for tgt in re.findall(r"label\s+%([\w.$-]+)", ln):
            if tgt in label_lines and label_lines[tgt] <= i:
                return True
    return False


def classify_function(body):
    """Raison de rejet au niveau fonction (priorité décroissante), ou None
    si la fonction est candidate au subset acyclique. Les raisons sont
    explicites : c'est la colonne « rejets » du rapport — jamais masquée."""
    low = body
    if re.search(r"\b(call|callbr|invoke)\b", low):
        return "appel"
    if _back_edge(low):
        return "boucle"
    if re.search(r"\b(load|store|alloca|atomicrmw|cmpxchg)\b", low):
        return "mémoire"
    from frontend import ll_unfaithful_reason
    if ll_unfaithful_reason(low):
        return "largeur"
    return None


def extract_text(text, rel, extract_loop_bodies=False):
    """Classification par fonction d'un texte LLVM. Retourne la liste de
    dicts : name, line, reason (None = candidate), blocks, skips.

    0.6.1 P1 — extract_loop_bodies : quand True, une fonction rejetée
    pour « boucle » (back-edge à borne dynamique) n'est PAS rejetée :
    on en extrait les segments purs à l'intérieur via l'AST
    (ast_scan_blocks), en conservant le contrôle de flux intact —
    seuls les segments de calcul pur sont optimisés."""
    from frontend import _ll_func_bodies, scan_ll_blocks
    out = []
    loop_functions = set()
    for fname, _params, body, ob in _ll_func_bodies(text):
        reason = classify_function(body)
        if reason == "boucle" and extract_loop_bodies:
            reason = None  # ne plus rejeter : extraction des corps de boucle
            loop_functions.add(fname)
        out.append({"name": fname, "file": rel,
                    "line": _line_of(text, ob), "reason": reason,
                    "blocks": [], "skips": []})
    blocks, skipped = scan_ll_blocks(text)
    by_name = {f["name"]: f for f in out}
    for b in blocks:
        e = by_name.get(b["func"])
        if e is not None:
            e["blocks"].append({"index": b.get("index"),
                                "prog": b["prog"], "consts": b["consts"],
                                "n_inputs": b["n_inputs"]})
    # 0.6.1 P1 : extraction des segments purs des fonctions à boucles
    if loop_functions:
        from ll_ast import ast_scan_blocks
        try:
            ast_blocks = ast_scan_blocks(text)
        except Exception:
            ast_blocks = []
        seen = {(b["func"], b.get("index")) for f in out
                for b in f["blocks"]}
        for b in ast_blocks:
            if b["func"] not in loop_functions:
                continue
            key = (b["func"], b.get("index"))
            if key in seen:
                continue
            seen.add(key)
            e = by_name.get(b["func"])
            if e is not None:
                e["blocks"].append({"index": b.get("index"),
                                    "prog": b["prog"], "consts": b["consts"],
                                    "n_inputs": b["n_inputs"]})
    for s in skipped:
        e = by_name.get(s.get("func"))
        if e is not None:
            e["skips"].append({"reason": s["reason"]})
    return out


def run_prove(entry_blocks, name, plan, use_cache=False):
    """Pipeline complet sur les blocs d'une fonction — retourne par bloc
    (status, cost, spec_cost). Sans oracle dispo, optimize le reporte
    honnêtement (FAILED/NO_LEAN) : jamais de PROVED sans preuve.
    use_cache : opt-in — le lookup rejoue TOUJOURS la preuve Lean (jamais
    de livrable cru), le statut reste fail-closed."""
    from pipeline import optimize
    import perf_trace
    results = []
    for b in entry_blocks:
        nm = "spec_" + re.sub(r"[^\w]", "_", name)[:40]
        try:
            # 0.6.2 — attribution de temps par spec (AEGIS_PERF_TRACE=1)
            # pour diagnostiquer les goulots restants (ex. diamond_0,
            # fmix64) sans modifier le chemin de production.
            with perf_trace.span(f"prove:{nm}_{b['index']}"):
                res = optimize(b["prog"], b["consts"], b["n_inputs"],
                               name=f"{nm}_{b['index']}",
                               smt_time_budget=plan["smt_budget"],
                               node_budget=plan["node_budget"],
                               engine_timeout=plan.get("engine_timeout", 600),
                               engine_threads=plan["threads"],
                               use_cache=use_cache, verbose=False, lean="inline",
                               width=64)
            results.append({"index": b["index"],
                            "status": res.get("status"),
                            "cost": res.get("cost"),
                            "spec_cost": res.get("spec_cost")})
        except Exception as exc:
            results.append({"index": b["index"], "status": "EXCEPTION",
                            "cost": None, "spec_cost": None,
                            "error": type(exc).__name__})
    return results


def summarize(funcs):
    total = len(funcs)
    rejected = [f for f in funcs if f["reason"] is not None]
    candidates = [f for f in funcs if f["reason"] is None]
    frontend_ok = [f for f in candidates if f["blocks"]]
    n_blocks = sum(len(f["blocks"]) for f in funcs)
    return {"total_functions": total, "rejected": len(rejected),
            "candidates": len(candidates), "frontend_ok": len(frontend_ok),
            "blocks": n_blocks,
            "reject_reasons": sorted(
                {f["reason"] for f in rejected})}


_TRACKER_SCOPE = {
    "boucle": "hors subset acyclique — analyse de boucle non planifiée",
    "mémoire": "load/store/alloca non modélisés — modélisation mémoire "
               "non planifiée",
    "appel": "analyse inter-procédurale non planifiée",
    "largeur": "ashr/icmp signé iN et i128 non fidèles — abaissage fidèle "
               "i8/i16/i32 fait (0.5.6), reste à modéliser",
    "frontend": "aucun bloc pur extrait — instructions non supportées "
                "ou fonction sans valeur entière",
}


def tracker(funcs):
    """Dette fonctionnelle : chaque refus devient une entrée suivie,
    agrégée par raison — rejets de classification (boucle, mémoire,
    appel) ET fonctions candidates dont aucun bloc n'est pur (frontend).
    Rien n'est masqué : c'est la colonne « à débloquer » de la roadmap.
    Retourne {raison: {count, functions, skip_reasons}}.

    Filtre du bruit (0.5.6) : les causes de skip du frontend ne sont
    rapportées QUE pour les fonctions candidates — pour une fonction
    déjà rejetée à la classification, les skips en sont une conséquence
    (ex. `load` → « instruction hors sous-ensemble ») et n'apportent
    rien : la cause racine est la raison de classification, déjà là."""
    out = {}
    for f in funcs:
        r = f["reason"]
        if r is None and f["blocks"]:
            continue
        if r is None:
            r = "frontend"
        reasons = set()
        if f["reason"] is None:
            reasons = {s.get("reason") for s in f.get("skips", [])
                       if s.get("reason")}
        e = out.setdefault(r, {"count": 0, "functions": [],
                               "skip_reasons": []})
        e["count"] += 1
        e["functions"].append(f["name"])
        for x in sorted(reasons):
            if x not in e["skip_reasons"]:
                e["skip_reasons"].append(x)
    return out


def tracker_md(funcs):
    t = tracker(funcs)
    if not t:
        return []
    lines = ["", "## Traqueur de refus — dette fonctionnelle", "",
             "Chaque refus est une entrée suivie : raison, fonctions",
             "concernées, ce qui la débloquerait. La dette est explicite,",
             "jamais masquée.", "",
             "| raison | nb | fonctions | cause détaillée | déblocage |",
             "|---|---|---|---|---|"]
    for r in sorted(t, key=lambda x: (-t[x]["count"], x)):
        e = t[r]
        fns = ", ".join(f"`{n}`" for n in e["functions"])
        cause = "; ".join(e["skip_reasons"]) or "—"
        scope = _TRACKER_SCOPE.get(r, "—")
        lines.append(f"| {r} | {e['count']} | {fns} | {cause} | {scope} |")
    return lines


def report_md(funcs, meta):
    s = summarize(funcs)
    lines = ["# Subset acyclique SPEC — rapport d'extraction",
             "", f"- {meta}", ""]
    lines += [
        "Périmètre fail-closed : acyclique uniquement (boucles rejetées),"
        " `load`/`store` rejetés, `gep`/`br`/`phi` acycliques acceptés"
        " (0.5.3), `icmp` complet (0.5.4). Les rejets sont listés, pas"
        " masqués.", ""]
    lines.append(f"**Résumé : {s['total_functions']} fonction(s) — "
                 f"{s['frontend_ok']} avec ≥ 1 bloc pur — "
                 f"{s['rejected']} rejet(s) — {s['blocks']} bloc(s) pur(s)**")
    if s["reject_reasons"]:
        lines.append("")
        lines.append("Raisons de rejet : " + ", ".join(s["reject_reasons"]))
    if any(b.get("dedup") for f in funcs for b in f.get("results", [])):
        lines.append("")
        lines.append("Déduplication 0.5.8 : les blocs identiques (même "
                     "programme, constantes et arité) partagent la preuve "
                     "du contenu unique — statut répliqué d'une preuve "
                     "réelle, jamais inventé (`--no-dedup` pour désactiver).")
    lines += ["",
              "| fonction | fichier:ligne | rejet | blocs purs | "
              "blocs prouvés | coût (spec → coût) |",
              "|---|---|---|---|---|---|"]
    for f in funcs:
        proven = [b for b in f.get("results", [])
                  if b.get("status") in ("PROVED", "CACHED",
                                         "CACHED_EXHAUSTIVE")]
        costs = [f"{b['spec_cost']} → {b['cost']}" for b in proven
                 if b.get("cost") is not None]
        lines.append(
            f"| `{f['name']}` | {f['file']}:{f['line']} "
            f"| {f['reason'] or '—'} | {len(f['blocks'])} "
            f"| {len(proven)} | {'; '.join(costs) or '—'} |")
    lines += tracker_md(funcs)
    lines.append("")
    return "\n".join(lines)


def _prove_entry(entry, plan, use_cache):
    """Worker --jobs : prouve les blocs d'une fonction. Processus séparé
    (ProcessPoolExecutor) : le moteur Rust et Bitwuzla sont des
    subprocess/imports natifs — l'isolation par processus évite toute
    question de thread-safety."""
    try:
        return run_prove(entry["blocks"], entry["name"], plan, use_cache)
    finally:
        try:
            import perf_trace
            if perf_trace.enabled():
                print("[PERF] " + json.dumps(perf_trace.snapshot(),
                                             sort_keys=True),
                      file=sys.stderr, flush=True)
        except Exception:
            pass


def _run_proofs(queue, plan, jobs, use_cache):
    """Prouve la file d'attente, séquentiel ou N processus. 0.6.1 :
    feedback en temps réel (⏳/✅ par entrée) pour que la CI n'affiche
    plus un long silence pendant les preuves longues — l'ordre des
    résultats reste préservé (rapport déterministe)."""
    import sys as _sys
    import time as _time
    t0 = _time.time()
    total = len(queue)
    if jobs > 1 and len(queue) > 1:
        from concurrent.futures import ProcessPoolExecutor, as_completed
        results = [None] * total
        with ProcessPoolExecutor(max_workers=jobs) as ex:
            futs = {}
            for i, e in enumerate(queue):
                print(f"  ⏳ [{i + 1}/{total}] preuve : {e['name']} "
                      f"({len(e['blocks'])} bloc(s))", file=_sys.stderr,
                      flush=True)
                futs[ex.submit(_prove_entry, e, plan, use_cache)] = (i, e)
            done = 0
            for fut in as_completed(futs):
                i, e = futs[fut]
                done += 1
                try:
                    results[i] = fut.result()
                    dt = _time.time() - t0
                    print(f"  ✅ [{done}/{total}] {e['name']} terminé "
                          f"({dt:.1f}s écoulées)", file=_sys.stderr,
                          flush=True)
                except Exception as exc:
                    results[i] = {"error": str(exc)}
                    print(f"  ❌ [{done}/{total}] {e['name']} : {exc}",
                          file=_sys.stderr, flush=True)
        return results
    results = []
    for i, e in enumerate(queue):
        print(f"  ⏳ [{i + 1}/{total}] preuve : {e['name']} "
              f"({len(e['blocks'])} bloc(s))", file=_sys.stderr, flush=True)
        results.append(_prove_entry(e, plan, use_cache))
        dt = _time.time() - t0
        print(f"  ✅ [{i + 1}/{total}] {e['name']} terminé ({dt:.1f}s)",
              file=_sys.stderr, flush=True)
    return results


def dedup_key(block):
    """Clé canonique d'un bloc : (prog, consts, n_inputs). Deux blocs de
    même clé donnent le MÊME théorème d'équivalence à prouver — la
    preuve peut donc être faite une seule fois et son résultat répliqué
    honnêtement (le statut répliqué est celui de la preuve réelle du
    contenu identique, jamais un statut inventé)."""
    return json.dumps([block["prog"], block["consts"], block["n_inputs"]],
                      sort_keys=True, default=str)


def _run_proofs_dedup(queue, plan, jobs, use_cache):
    """0.5.8 — déduplique les blocs identiques AVANT la file de preuves :
    un seul passage pipeline par contenu unique (l'ordre et --jobs
    s'appliquent aux contenus uniques), puis réplique le résultat sur
    chaque occurrence (champ `dedup` = True sur les répliques). Retourne
    (results par entrée d'origine, infos de dédup)."""
    first_by_key = {}
    first_owner = {}
    uniq = []
    keys_per_entry = []
    for ei, entry in enumerate(queue):
        keys = []
        for bi, b in enumerate(entry["blocks"]):
            k = dedup_key(b)
            keys.append(k)
            if k not in first_by_key:
                first_by_key[k] = len(uniq)
                first_owner[k] = (ei, bi)
                uniq.append({"name": entry["name"], "blocks": [b],
                             "reason": None, "skips": []})
        keys_per_entry.append(keys)
    res_uniq = _run_proofs(uniq, plan, jobs, use_cache)
    by_key = {k: res_uniq[i][0] for k, i in first_by_key.items()}
    results = []
    for ei, entry in enumerate(queue):
        out = []
        for bi, b in enumerate(entry["blocks"]):
            k = keys_per_entry[ei][bi]
            r = dict(by_key[k])
            r["index"] = b["index"]
            r["dedup"] = first_owner[k] != (ei, bi)
            out.append(r)
        results.append(out)
    total = sum(len(e["blocks"]) for e in queue)
    info = {"blocks_unique": len(uniq), "blocks_total": total,
            "dedup_saved": total - len(uniq)}
    return results, info


def report_csv(funcs):
    """Rapport CSV plat (intégration dashboards tiers) — mêmes données
    que le rapport Markdown, une ligne par fonction."""
    import csv as _csv
    import io as _io
    buf = _io.StringIO()
    w = _csv.writer(buf)
    w.writerow(["fonction", "fichier", "ligne", "rejet", "blocs_purs",
                "blocs_prouves", "couts"])
    for f in funcs:
        proven = [b for b in f.get("results", [])
                  if b.get("status") in ("PROVED", "CACHED",
                                         "CACHED_EXHAUSTIVE")]
        costs = "; ".join(f"{b['spec_cost']} -> {b['cost']}"
                          for b in proven if b.get("cost") is not None)
        w.writerow([f["name"], f["file"], f["line"], f["reason"] or "",
                    len(f["blocks"]), len(proven), costs])
    return buf.getvalue()


SARIF_SCHEMA = ("https://raw.githubusercontent.com/oasis-tcs/sarif-spec/"
                "master/Schemata/sarif-schema-2.1.0.json")


def report_sarif(funcs, version):
    """Rapport SARIF 2.1.0 — chaque rejet explicite devient un result
    (level warning, ruleId = raison, message = déblocage du traqueur).
    Aucun rejet masqué : c'est le format que consomment les dashboards
    CI (GitHub code scanning, etc.)."""
    scope = _TRACKER_SCOPE
    rules = []
    seen = set()
    results = []
    for f in funcs:
        r = f["reason"]
        if r is None:
            continue
        if r not in seen:
            seen.add(r)
            rules.append({
                "id": r,
                "shortDescription": {"text": scope.get(r, r)},
            })
        results.append({
            "ruleId": r,
            "level": "warning",
            "message": {"text": scope.get(r, r)},
            "locations": [{
                "physicalLocation": {
                    "artifactLocation": {"uri": f["file"]},
                    "region": {"startLine": f["line"]},
                }
            }],
        })
    return json.dumps({
        "$schema": SARIF_SCHEMA,
        "version": "2.1.0",
        "runs": [{
            "tool": {"driver": {
                "name": "Aegis-bv",
                "version": version,
                "informationUri": "https://github.com/ZeroxLeVrai/Aegis-bv",
                "rules": rules,
            }},
            "results": results,
        }],
    }, ensure_ascii=False, indent=1)


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("dir_ll", help="répertoire de fichiers .ll (ou fichier)")
    ap.add_argument("--json", default=None, metavar="CHEMIN")
    ap.add_argument("--md", default=None, metavar="CHEMIN")
    ap.add_argument("--prove", action="store_true",
                    help="lance le pipeline complet (egraph/Rust/SMT/Lean) "
                         "sur chaque bloc pur — sinon classification "
                         "frontend seule")
    ap.add_argument("--jobs", default="1", metavar="N|auto",
                    help="parallélise les preuves sur N processus "
                         "('auto' = nb de CPU, plafonné à 8 ; défaut : 1) ; "
                         "l'ordre du rapport est préservé")
    ap.add_argument("--cache", action="store_true",
                    help="réutilise le cache de preuves — le lookup rejoue "
                         "TOUJOURS la preuve Lean, jamais de livrable cru")
    ap.add_argument("--no-dedup", dest="dedup", action="store_false",
                    help="désactive la déduplication des blocs identiques "
                         "(défaut : déduplication active — un seul passage "
                         "pipeline par contenu unique, résultat répliqué)")
    ap.add_argument("--functions", default=None, metavar="N1,N2",
                    help="traite seulement ces fonctions (noms exacts, "
                         "séparés par des virgules) — usage ciblé/itératif")
    ap.add_argument("--profile", default=None, metavar="PROFIL")
    ap.add_argument("--limit", type=int, default=None,
                    help="limite le nombre de fonctions prouvées")
    ap.add_argument("--out-dir", default=None, metavar="RÉP",
                    help="regroupe les livrables du run : report.md, "
                         "report.json et formats --format (noms par "
                         "défaut, écrasés par --md/--json explicites)")
    ap.add_argument("--format", nargs="+", default=[], metavar="FMT",
                    choices=("csv", "sarif"),
                    help="formats additionnels : csv (table plate) et/ou "
                         "sarif (2.1.0, rejets explicites en results)")
    ap.add_argument("--extract-loop-bodies", action="store_true",
                    help="0.6.1 P1 : au lieu de rejeter les fonctions "
                         "avec boucles (back-edge), extraire les segments "
                         "purs à l'intérieur via l'AST et les optimiser "
                         "en conservant le contrôle de flux intact")
    args = ap.parse_args(argv)
    if args.jobs == "auto":
        jobs = max(1, min(os.cpu_count() or 1, 8))
    else:
        try:
            jobs = int(args.jobs)
        except ValueError:
            ap.error("--jobs doit être un entier ou 'auto'")
        if jobs < 1:
            ap.error("--jobs doit être ≥ 1")
    wanted = None
    if args.functions:
        wanted = [s.strip() for s in args.functions.split(",") if s.strip()]
        if not wanted:
            ap.error("--functions : liste vide")

    src = args.dir_ll
    files = []
    if os.path.isfile(src):
        files.append(src)
    else:
        for dirpath, _dirs, names in os.walk(src):
            files += [os.path.join(dirpath, n) for n in sorted(names)
                      if n.lower().endswith(".ll")]
    if not files:
        print(f"aucun .ll trouvé sous {src}", file=sys.stderr)
        return 2
    plan = None
    if args.prove:
        from resources import resolve_resource_plan
        plan = resolve_resource_plan(
            profile=args.profile or os.environ.get("AEGIS_PROFILE")
            or "balanced")

    funcs, prove_queue = [], []
    n_done = 0
    for path in files:
        rel = os.path.relpath(path, src if os.path.isdir(src)
                              else os.path.dirname(src))
        with open(path, encoding="utf-8", errors="replace") as f:
            text = f.read()
        for entry in extract_text(text, rel,
                                  extract_loop_bodies=args.extract_loop_bodies):
            if wanted and entry["name"] not in wanted:
                continue
            if args.prove and entry["blocks"] and entry["reason"] is None \
                    and (args.limit is None or n_done < args.limit):
                n_done += len(entry["blocks"])
                prove_queue.append(entry)
            funcs.append(entry)

    if wanted and not funcs:
        print(f"aucune fonction ne correspond à --functions "
              f"({', '.join(wanted)})", file=sys.stderr)
        return 2

    dedup_info = None
    if prove_queue:
        if args.dedup:
            results, dedup_info = _run_proofs_dedup(
                prove_queue, plan, jobs, args.cache)
        else:
            results = _run_proofs(prove_queue, plan, jobs, args.cache)
        for entry, res in zip(prove_queue, results):
            entry["results"] = res

    s = summarize(funcs)
    if dedup_info:
        s["blocks_unique"] = dedup_info["blocks_unique"]
        s["dedup_saved"] = dedup_info["dedup_saved"]
    print(f"fonctions : {s['total_functions']} | ≥1 bloc pur : "
          f"{s['frontend_ok']} | rejets : {s['rejected']} "
          f"({', '.join(s['reject_reasons']) or '—'}) | "
          f"blocs purs : {s['blocks']}"
          + (f" | uniques : {s['blocks_unique']} "
             f"(dédup : −{s['dedup_saved']})" if dedup_info else ""))
    if args.prove:
        proven = sum(1 for f in funcs for b in f.get("results", [])
                     if b.get("status") in ("PROVED", "CACHED",
                                            "CACHED_EXHAUSTIVE"))
        print(f"blocs prouvés : {proven}")

    out = {"schema": "aegis_spec/2",
           "meta": {"source": src, "prove": bool(args.prove),
                    "profile": args.profile, "jobs": jobs,
                    "dedup": bool(args.prove and args.dedup),
                    "functions": wanted},
           "summary": s, "tracker": tracker(funcs), "functions": funcs}
    import aegis_bv
    json_path = args.json
    md_path = args.md
    fmt_dir = args.out_dir or (os.path.dirname(os.path.abspath(json_path))
                               if json_path else ".")
    if args.out_dir:
        os.makedirs(args.out_dir, exist_ok=True)
        json_path = json_path or os.path.join(args.out_dir, "report.json")
        md_path = md_path or os.path.join(args.out_dir, "report.md")
    if json_path:
        d = os.path.dirname(os.path.abspath(json_path)) or "."
        os.makedirs(d, exist_ok=True)
        with open(json_path, "w", encoding="utf-8") as f:
            json.dump(out, f, ensure_ascii=False, indent=1, default=str)
        print(f"JSON → {json_path}")
    if md_path:
        md = report_md(funcs, f"source : {src} ; version : "
                              f"{aegis_bv.__version__} ; prove : "
                              f"{bool(args.prove)}")
        d = os.path.dirname(os.path.abspath(md_path)) or "."
        os.makedirs(d, exist_ok=True)
        with open(md_path, "w", encoding="utf-8") as f:
            f.write(md)
        print(f"Markdown → {md_path}")
    for fmt in args.format:
        if fmt == "csv":
            path = os.path.join(fmt_dir, "report.csv")
            with open(path, "w", encoding="utf-8", newline="") as f:
                f.write(report_csv(funcs))
        elif fmt == "sarif":
            path = os.path.join(fmt_dir, "report.sarif")
            with open(path, "w", encoding="utf-8") as f:
                f.write(report_sarif(funcs, aegis_bv.__version__))
        print(f"{fmt.upper()} → {path}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
