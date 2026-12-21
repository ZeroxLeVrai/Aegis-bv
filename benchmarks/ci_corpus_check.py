#!/usr/bin/env python3
"""0.5.8 — Corpus clang réel en CI : compile les sources C du dépôt
(benchmarks/spec_corpus/*.c) avec le clang du runner, extrait le subset
acyclique, lance le pipeline complet (egraph → Rust → SMT → Lean 4.28.0,
Bitwuzla si installé) et vérifie les INVARIANTS fail-closed sur le JSON :

  * aucun statut inventé : tout statut ∈ {PROVED, CACHED,
    CACHED_EXHAUSTIVE, FAILED, CANDIDATE, …} — jamais « PROVED » sans
    preuve (le pipeline le garantit, on le re-vérifie ici) ;
  * aucune EXCEPTION de pipeline (un crash est un bug, pas un refus) ;
  * chaque rejet a une raison explicite ∈ périmètre connu ;
  * couverture frontend et preuves ≥ seuils calibrés sur ce corpus
    (run SPEC 49656706060 : speck_round/fmix64/… extrait et prouvé).

Sortie : rapport Markdown + JSON dans --out-dir (défaut /tmp/aegis_corpus).
Code retour 0 = invariants respectés, 2 = écart (la CI échoue).

Usage : python3 benchmarks/ci_corpus_check.py [dir_ll] [--out-dir RÉP]
Sans dir_ll : compile spec_corpus/*.c lui-même (clang requis).
"""
import argparse
import glob
import json
import os
import shutil
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
for _p in (ROOT, os.path.join(ROOT, "aegis_bv")):
    if _p not in sys.path:
        sys.path.insert(0, _p)

# 0.6.1 — compilation Rust rapide en CI : -O1 sans LTO au lieu de
# -O3+LTO fat (~30 s → ~8 s). Les flags n'affectent que la perf du
# binaire compilé, JAMAIS sa correction (fail-closed inchangé).
# Posé AVANT tout import de engine/ll_ast/egraph.
os.environ.setdefault("AEGIS_FAST_COMPILE", "1")

CORPUS = os.path.join(HERE, "spec_corpus")
VALID_STATUSES = {"PROVED", "CACHED", "CACHED_EXHAUSTIVE", "FAILED",
                  "CANDIDATE", "NO_LEAN", "BUDGET_EXHAUSTED"}
VALID_REJECTS = {"boucle", "mémoire", "appel", "largeur", "frontend"}
MIN_FRONTEND_OK = 8
MIN_BLOCKS = 8
MIN_PROVED = 4


def compile_corpus(dest):
    """Recette documentée du corpus (spec_corpus/README.md) :
    clang -O0 -Xclang -disable-O0-optnone puis `opt -passes=mem2reg`
    — SSA élagué sans bruit d'optimisation, le même profil d'IR que les
    fixtures golden (l'IR -O1 réassocie les mul et rend le bit-blasting
    SMT bien plus dur : constaté en CI, 1 preuve au lieu de 4+)."""
    if shutil.which("opt") is None:
        raise SystemExit("opt (LLVM) introuvable — installez le paquet "
                         "llvm (recette spec_corpus/README.md)")
    os.makedirs(dest, exist_ok=True)
    for src in sorted(glob.glob(os.path.join(CORPUS, "*.c"))):
        out = os.path.join(dest, os.path.basename(src)[:-2] + ".ll")
        subprocess.run(["clang", "-O0", "-Xclang", "-disable-O0-optnone",
                        "-S", "-emit-llvm", "-o", out, src], check=True)
        subprocess.run(["opt", "-passes=mem2reg", "-S", "-o", out, out],
                       check=True)
    return dest


def check(data):
    """Vérifie les invariants fail-closed sur le JSON spec_extract.
    Retourne la liste des écarts (vide = conforme)."""
    errs = []
    s = data["summary"]
    if s["frontend_ok"] < MIN_FRONTEND_OK:
        errs.append(f"frontend_ok={s['frontend_ok']} < {MIN_FRONTEND_OK}")
    if s["blocks"] < MIN_BLOCKS:
        errs.append(f"blocs={s['blocks']} < {MIN_BLOCKS}")
    proved = 0
    for f in data["functions"]:
        if f["reason"] is not None and f["reason"] not in VALID_REJECTS:
            errs.append(f"rejet hors périmètre : {f['name']} "
                        f"→ {f['reason']}")
        for b in f.get("results", []):
            st = b.get("status")
            if st is None:
                errs.append(f"statut manquant : {f['name']} "
                            f"bloc {b.get('index')}")
                continue
            if st == "EXCEPTION":
                errs.append(f"EXCEPTION pipeline : {f['name']} "
                            f"bloc {b.get('index')} "
                            f"({b.get('error', '?')})")
            elif st not in VALID_STATUSES:
                errs.append(f"statut inconnu : {f['name']} "
                            f"bloc {b.get('index')} → {st}")
            elif st in ("PROVED", "CACHED", "CACHED_EXHAUSTIVE"):
                proved += 1
    if proved < MIN_PROVED:
        errs.append(f"blocs prouvés={proved} < {MIN_PROVED}")
    return errs, proved


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("dir_ll", nargs="?", default=None)
    ap.add_argument("--out-dir", default="/tmp/aegis_corpus")
    ap.add_argument("--profile", default="max")
    args = ap.parse_args(argv)

    src = args.dir_ll
    tmp = None
    if src is None:
        tmp = tempfile.mkdtemp(prefix="aegis_corpus_ll_")
        src = compile_corpus(tmp)
        print(f"corpus compilé (clang) → {src}")
    elif not os.path.isdir(src):
        print(f"répertoire introuvable : {src}", file=sys.stderr)
        return 2

    from benchmarks.spec_extract import main as extract_main
    os.makedirs(args.out_dir, exist_ok=True)
    jout = os.path.join(args.out_dir, "report.json")
    code = extract_main([src, "--prove", "--profile", args.profile,
                         "--jobs", "auto",
                         "--json", jout, "--md",
                         os.path.join(args.out_dir, "report.md")])
    if code != 0:
        print("extraction en échec — voir ci-dessus", file=sys.stderr)
        return 2
    with open(jout, encoding="utf-8") as fh:
        data = json.load(fh)
    errs, proved = check(data)
    s = data["summary"]
    print(f"invariants : frontend_ok={s['frontend_ok']} "
          f"blocs={s['blocks']} prouvés={proved} "
          f"rejets={s['rejected']}")
    if errs:
        for e in errs:
            print("ÉCART : " + e, file=sys.stderr)
        return 2
    print("corpus clang réel : invariants fail-closed respectés")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
