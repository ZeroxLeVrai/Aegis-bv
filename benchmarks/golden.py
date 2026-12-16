"""Golden verdicts — fixture anti-régression des verdicts Aegis-bv.

La fixture JSON (`golden_verdicts.json`) embarque les sources .ll ET les
verdicts attendus : classification par fonction (rejets explicites —
boucle, mémoire, appel, largeur), nombre de blocs purs extraits et,
si `--prove`, les statuts de preuve par bloc. La CI échoue si un
verdict change sans justification : le changement est visible, discuté
dans la PR, et la fixture est régénérée explicitement.

Zéro dépendance : la partie classification/extraction est déterministe
et ne demande NI clang NI oracles. Pour figer les statuts de preuve du
vrai corpus clang, l'utilisateur ajoute ses .ll compilés :

    python3 benchmarks/golden.py --add spec_ll/*.ll --prove --update

(les statuts instables — TIMEOUT, EXCEPTION — sont enregistrés mais
exclus de la comparaison : ils dépendent des budgets machine, pas du
comportement du pipeline).

Usage :
    python3 benchmarks/golden.py                # vérifie, exit 1 si écart
    python3 benchmarks/golden.py --update       # régénère les verdicts
    python3 benchmarks/golden.py --add a.ll b.ll [--prove] --update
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

DEFAULT_FIXTURE = os.path.join(HERE, "golden_verdicts.json")
FIXTURE_VERSION = 1
UNSTABLE_STATUSES = ("TIMEOUT", "EXCEPTION")


def build_verdicts(sources, prove=False, plan=None):
    """Verdicts courants pour {fichier_rel: texte_ll}.

    Retourne le dict complet de la fixture (hors sources). Partie
    classification toujours calculée ; statuts de preuve seulement si
    `prove` ET oracles disponibles — sinon la fixture reste sans
    statuts (honnête : on n'invente pas de verdict).
    """
    from benchmarks.spec_extract import extract_text, run_prove
    verdicts = {}
    statuses_all = {}
    for rel in sorted(sources):
        funcs = extract_text(sources[rel], rel)
        functions = {}
        statuses = {}
        for f in funcs:
            functions[f["name"]] = {"reason": f["reason"],
                                    "blocks": len(f["blocks"])}
            if prove and f["blocks"]:
                res = run_prove(f["blocks"], f["name"], plan or
                                {"smt_budget": 5, "node_budget": 200000,
                                 "threads": 1})
                st = {str(r["index"]): r["status"] for r in res}
                if st:
                    statuses[f["name"]] = st
        verdicts[rel] = {"functions": functions}
        if statuses:
            statuses_all[rel] = statuses
    out = {"version": FIXTURE_VERSION, "prove": bool(statuses_all),
           "verdicts": verdicts}
    if statuses_all:
        out["statuses"] = statuses_all
    return out


def check(fixpath=DEFAULT_FIXTURE, prove=False, plan=None):
    """Compare les verdicts courants à la fixture. Retourne la liste des
    écarts (vide = conforme). Les statuts instables enregistrés
    (TIMEOUT, EXCEPTION) sont exclus de la comparaison."""
    with open(fixpath, encoding="utf-8") as fh:
        fix = json.load(fh)
    sources = fix.get("sources", {})
    want = fix.get("verdicts", {})
    got = build_verdicts(sources, prove=False, plan=plan)["verdicts"]
    diffs = []
    for rel in sorted(set(want) | set(got)):
        if rel not in got:
            diffs.append(f"{rel} : absent du run courant")
            continue
        if rel not in want:
            diffs.append(f"{rel} : nouvelle source absente de la fixture")
            continue
        wf, gf = want[rel]["functions"], got[rel]["functions"]
        for name in sorted(set(wf) | set(gf)):
            if name not in gf:
                diffs.append(f"{rel}:{name} : fonction disparue")
                continue
            if name not in wf:
                diffs.append(f"{rel}:{name} : nouvelle fonction "
                             "(mettre à jour la fixture si justifié)")
                continue
            w, g = wf[name], gf[name]
            if w["reason"] != g["reason"]:
                diffs.append(f"{rel}:{name} : rejet "
                             f"{w['reason']!r} → {g['reason']!r}")
            if w["blocks"] != g["blocks"]:
                diffs.append(f"{rel}:{name} : blocs "
                             f"{w['blocks']} → {g['blocks']}")
    if fix.get("statuses") and prove:
        have_oracles = _oracles_present()
        if have_oracles:
            from benchmarks.spec_extract import run_prove
            for rel, by_fn in fix["statuses"].items():
                for name, st in by_fn.items():
                    f = _find_func(sources[rel], name)
                    if f is None or not f["blocks"]:
                        diffs.append(f"{rel}:{name} : statuts figés mais "
                                     "aucun bloc extrait")
                        continue
                    res = run_prove(f["blocks"], name, plan or
                                    {"smt_budget": 5,
                                     "node_budget": 200000,
                                     "threads": 1})
                    got_st = {str(r["index"]): r["status"] for r in res}
                    for idx, wst in sorted(st.items()):
                        if any(u in str(wst) for u in UNSTABLE_STATUSES):
                            continue
                        gst = got_st.get(idx)
                        if gst != wst:
                            diffs.append(f"{rel}:{name}[{idx}] : statut "
                                         f"{wst!r} → {gst!r}")
    return diffs


def _oracles_present():
    try:
        from lean_server import HAVE_LEAN
    except Exception:
        return False
    return bool(HAVE_LEAN)


def _find_func(text, name):
    from benchmarks.spec_extract import extract_text
    for f in extract_text(text, name):
        if f["name"] == name:
            return f
    return None


def update(fixpath, add_paths=(), prove=False, plan=None):
    """Régénère la fixture : sources existantes + fichiers ajoutés."""
    if os.path.exists(fixpath):
        with open(fixpath, encoding="utf-8") as fh:
            fix = json.load(fh)
        sources = dict(fix.get("sources", {}))
    else:
        sources = {}
    for p in add_paths:
        with open(p, encoding="utf-8") as fh:
            sources[os.path.basename(p)] = fh.read()
    out = build_verdicts(sources, prove=prove, plan=plan)
    out["sources"] = sources
    with open(fixpath, "w", encoding="utf-8") as fh:
        json.dump(out, fh, ensure_ascii=False, indent=1, sort_keys=True)
        fh.write("\n")
    return out


def main(argv=None):
    ap = argparse.ArgumentParser(
        description="Golden verdicts — fixture anti-régression")
    ap.add_argument("--fixture", default=DEFAULT_FIXTURE)
    ap.add_argument("--update", action="store_true",
                    help="régénère les verdicts (et ajoute --add)")
    ap.add_argument("--add", nargs="*", default=[],
                    metavar="FICHIER.ll",
                    help="fichiers .ll à ajouter aux sources de la fixture")
    ap.add_argument("--prove", action="store_true",
                    help="inclure les statuts de preuve (oracles requis)")
    args = ap.parse_args(argv)
    plan = None
    if args.prove:
        try:
            from resources import resolve_resource_plan
            plan = resolve_resource_plan(
                profile=os.environ.get("AEGIS_PROFILE") or "balanced",
                n_threads=1)
        except Exception:
            plan = {"smt_budget": 5, "node_budget": 200000, "threads": 1}
    if args.update or args.add:
        out = update(args.fixture, args.add, args.prove, plan)
        n = sum(len(v["functions"]) for v in out["verdicts"].values())
        print(f"fixture → {args.fixture} : {len(out['sources'])} source(s), "
              f"{n} fonction(s), prove={out['prove']}")
        return 0
    diffs = check(args.fixture, prove=args.prove, plan=plan)
    if diffs:
        print(f"ÉCARTS aux verdicts dorés ({len(diffs)}) :")
        for d in diffs:
            print(f"  - {d}")
        print("Si le changement est justifié, régénère : "
              "python3 benchmarks/golden.py --update "
              "(et explique dans la PR).")
        return 1
    print("verdicts dorés : conformes")
    return 0


if __name__ == "__main__":
    sys.exit(main())
