#!/usr/bin/env python3
"""0.5.0 — runner « Aegis-bv vs Clang -O3 ».

Usage :
    python3 benchmarks/run.py [--limit N] [--json CHEMIN] [--cpu CPU]
                              [--profile PROFIL]

Pour chacun des 46 benchmarks du panel : clang -O3 -S -emit-llvm → llvm-mca
(mesure clang), puis pipeline Aegis-bv complet → llvm-mca sur l'IR
AVANT et APRÈS optimisation. Le pipeline respecte le plan de ressources
du profil actif (resolve_resource_plan : timeout SMT 15 s en balanced,
budget nœuds et threads du moteur — 0.5.0, ex-banc réel). Fail-soft :
llvm-mca ou clang absent → mesure None, comptée honnêtement dans le
résumé ; l'équivalence du candidat reste prouvée par les oracles du
pipeline (Lean 4 inclus) — aucune ligne n'est produite pour un candidat
non prouvé.
"""
import argparse
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
for _p in (ROOT, os.path.join(ROOT, "aegis_bv")):
    if _p not in sys.path:
        sys.path.insert(0, _p)

from benchmarks import suite  # noqa: E402


def _clear_caches():
    """0.5.4 — vide les caches AVANT le run (chronométrage à froid).

    Deux caches seulement : le binaire du moteur Rust (.build, recompilé
    au premier bench) et le cache de preuves content-addressé. Aucun
    oracle n'est touché.
    """
    import shutil
    import engine as engine_mod
    import cache as cache_mod
    removed = []
    if os.path.isdir(engine_mod.BUILD_DIR):
        shutil.rmtree(engine_mod.BUILD_DIR)
        removed.append(engine_mod.BUILD_DIR)
    cp = cache_mod._cache_path()
    if os.path.exists(cp):
        os.remove(cp)
        removed.append(cp)
    return removed


def _resolve_plan(profile=None):
    """0.5.0 — plan de ressources du profil actif (jamais les oracles)."""
    from resources import resolve_resource_plan
    return resolve_resource_plan(
        profile=profile or os.environ.get("AEGIS_PROFILE") or "balanced")


def _optimize_worker(args):
    """0.5.5 — worker pour --jobs ≥ 2 (ProcessPoolExecutor).

    Chaque worker reçoit (bench, plan) et tourne avec engine_threads=1 :
    sur une machine à N cœurs, N bancs en parallèle à 1 thread battent
    N/2 bancs séquentiels à 2 threads (mesuré Colab 2 vCPU). La banque
    CEX et les écritures cache sont les mêmes qu'en séquentiel.
    """
    bench, plan = args
    worker_plan = dict(plan, threads=1)
    return _optimize(bench, worker_plan)


def _optimize(bench, plan=None):
    """Pipeline Aegis-bv complet sur une spec du banc (oracles + Lean)."""
    from pipeline import optimize
    if plan is None:
        plan = _resolve_plan()
    return optimize(bench["prog"], bench["consts"], bench["n_inputs"],
                    name=f"bench_{bench['name']}", width=bench["width"],
                    smt_time_budget=plan["smt_budget"],
                    node_budget=plan["node_budget"],
                    engine_threads=plan["threads"],
                    use_cache=False, verbose=False, lean="inline")


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--limit", type=int, default=None,
                    help="limite le nombre de benchmarks mesurés")
    ap.add_argument("--json", default=None, metavar="CHEMIN",
                    help="écrit aussi les résultats bruts en JSON")
    ap.add_argument("--cpu", default=None, metavar="CPU",
                    help="-mcpu transmis à llvm-mca (défaut : llvm-mca natif)")
    ap.add_argument("--clang", default="clang", metavar="EXE")
    ap.add_argument("--report", default=None, metavar="CHEMIN",
                    help="0.4.8 : écrit le rapport Markdown comparatif "
                         "(défaut : benchmarks/report.md si --report sans "
                         "valeur n'est pas requis — passer un chemin)")
    ap.add_argument("--jobs", type=int, default=1, metavar="N",
                    help="0.5.5 : pré-calcule les optimisations en "
                         "parallèle (ProcessPoolExecutor, engine_threads=1 "
                         "par worker ; défaut 1 = séquentiel, "
                         "comportement inchangé)")
    ap.add_argument("--cold", action="store_true",
                    help="0.5.4 : vide les caches (moteur Rust .build + "
                         "cache de preuves) avant le run — mesure à froid ; "
                         "le mode est noté dans le résumé et le rapport")
    ap.add_argument("--profile", default=None, metavar="PROFIL",
                    help="0.5.0 : profil de ressources (eco/balanced/max/"
                         "extreme, défaut : AEGIS_PROFILE ou balanced) — "
                         "borne le timeout SMT (15 s en balanced), le "
                         "budget nœuds et les threads du moteur")
    args = ap.parse_args(argv)

    plan = _resolve_plan(args.profile)
    mode = "cold" if args.cold else "warm"
    if args.cold:
        removed = _clear_caches()
        print(f"mode cold — caches vidés : {len(removed)} "
              f"({', '.join(removed) if removed else 'rien à vider'})")

    limit = args.limit
    if args.jobs and args.jobs > 1:
        from concurrent.futures import ProcessPoolExecutor
        all_benches = suite.benches()
        selected = all_benches[:limit] if limit is not None else all_benches
        print(f"pré-calcul parallèle : {len(selected)} bench(s) "
              f"sur {args.jobs} workers (engine_threads=1 chacun)")
        with ProcessPoolExecutor(max_workers=args.jobs) as pool:
            results = list(pool.map(_optimize_worker,
                                    [(b, plan) for b in selected]))
        pre = {b["name"]: r for b, r in zip(selected, results)}
        rows = suite.run_suite(
            clang=args.clang, cpu=args.cpu, limit=limit,
            optimize_fn=lambda bench: pre.get(bench["name"]))
    else:
        rows = suite.run_suite(clang=args.clang, cpu=args.cpu,
                               limit=limit,
                               optimize_fn=lambda bench: _optimize(bench,
                                                                   plan))
    measured_clang = sum(1 for r in rows if r.get("clang"))
    aegis_rows = [r for r in rows if "aegis_after" in r]
    measured_aegis = sum(1 for r in aegis_rows if r.get("aegis_after"))
    gains = [r["aegis_after"][0] - r["aegis_before"][0]
             for r in aegis_rows
             if r.get("aegis_after") and r.get("aegis_before")]
    print(f"{'bench':<12} {'family':<10} {'clang':>8} "
          f"{'before':>8} {'after':>8} {'gain':>8}")
    for r in rows:
        fmt = lambda m: f"{m[0]:8.2f}" if m else "     n/a"
        after = r.get("aegis_after")
        before = r.get("aegis_before")
        gain = f"{before[0] - after[0]:8.2f}" if after and before else "     n/a"
        print(f"{r['name']:<12} {r['family']:<10} {fmt(r.get('clang'))} "
              f"{fmt(before)} {fmt(after)} {gain}")
    print(f"\n{len(rows)} benchmarks — clang mesuré : {measured_clang}, "
          f"aegis mesuré : {measured_aegis} "
          f"(llvm-mca/clang absents → n/a ; fail-soft)")
    if gains:
        mean_gain = sum(gains) / len(gains)
        print(f"gain RThroughput moyen Aegis : {mean_gain:+.3f} "
              f"sur {len(gains)} bloc(s) prouvé(s) et mesuré(s)")
    if args.json:
        out = {"rows": rows, "measured_clang": measured_clang,
               "measured_aegis": measured_aegis}
        d = os.path.dirname(os.path.abspath(args.json)) or "."
        os.makedirs(d, exist_ok=True)
        with open(args.json, "w", encoding="utf-8") as f:
            json.dump(out, f, ensure_ascii=False, indent=1, default=str)
        print(f"JSON → {args.json}")
    if args.report:
        from benchmarks.report_md import report_md
        import aegis_bv
        md = report_md(rows, meta={
            "version": aegis_bv.__version__,
            "cpu": args.cpu or "natif llvm-mca",
            "clang": args.clang,
            "mode": mode,
        })
        d = os.path.dirname(os.path.abspath(args.report)) or "."
        os.makedirs(d, exist_ok=True)
        with open(args.report, "w", encoding="utf-8") as f:
            f.write(md)
        print(f"Markdown → {args.report}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
