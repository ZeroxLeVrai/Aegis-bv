"""0.4.4 roadmap 2 — point d'entrée opt-aegis : passe module LLVM IR complet.

Traite un module .ll MULTI-FONCTIONS : chaque DAG pur de calcul (donnée ou
contrôle-plat) est isolé par le scanner (les constructions à effet de bord
ou à sémantique non modélisée — load/store/call/alloca, getelementptr/ptr,
phi à N prédécesseurs, switch/invoke — servent de BARRIÈRES et sont
ignorées avec un motif explicite), optimisé par le pipeline complet, puis
réécrit IN-PLACE après preuve Lean 4 (fail-closed : un bloc non prouvé
reste strictement inchangé). Le module résultant est validé par
`opt -passes=verify` quand LLVM est installé (fail-soft : sans `opt`, le
statut de vérification est honnêtement SKIP_NO_OPT ; en cas d'échec de
vérification, le module ORIGINAL est rendu — jamais un module invalide).
"""
import argparse
import os
import re
import shutil
import subprocess
import sys
import tempfile


def _sanitize_func_name(fname):
    return re.sub(r"[^A-Za-z0-9_]", "_", fname) or "f"


def llvm_verify(text, timeout=60):
    """Vérifie la cohérence SSA du module via `opt -passes=verify`.

    Retourne "OK", "FAIL", ou "SKIP_NO_OPT" (LLVM absent — fail-soft)."""
    opt = shutil.which("opt")
    if not opt:
        return "SKIP_NO_OPT"
    fd, path = tempfile.mkstemp(prefix="aegis_verify_", suffix=".ll")
    try:
        with os.fdopen(fd, "w", encoding="utf-8") as f:
            f.write(text)
        try:
            r = subprocess.run(
                [opt, "-passes=verify", "-disable-output", path],
                capture_output=True, text=True, timeout=timeout)
        except (subprocess.TimeoutExpired, OSError):
            return "FAIL"
        return "OK" if r.returncode == 0 else "FAIL"
    finally:
        if os.path.exists(path):
            os.remove(path)


def optimize_module(text, optimize_fn=None, max_cost=6, smt_instrs=6,
                    width=64, verbose=True):
    """Passe complète : scan → optimisation par bloc → réécriture in-place.

    optimize_fn : injectable (tests) ; défaut = pipeline.optimize (lean
    inline — seuls les blocs PROVED sont réécrits). Retourne
    (module_text_final, report) ; en cas d'échec de `opt -passes=verify`,
    le module ORIGINAL est rendu avec report["verify"]="FAIL" (fail-closed).
    """
    from frontend import scan_ll_blocks
    from slicer import rewrite_ll_blocks
    if optimize_fn is None:
        from pipeline import optimize as optimize_fn
    blocks, skipped = scan_ll_blocks(text)
    omap = {}
    rows = []
    for b in blocks:
        name = f"aegis_{_sanitize_func_name(b['func'])}_{b['index']}"
        try:
            res = optimize_fn(b["prog"], b["consts"], b["n_inputs"],
                              name=name, max_cost=max_cost,
                              smt_instrs=smt_instrs, width=width,
                              use_cache=False, lean="inline")
        except Exception as exc:
            if verbose:
                print(f"  ✗ {b['func']}#{b['index']} : "
                      f"erreur étage ({type(exc).__name__})")
            res = {"status": "FAILED"}
        status = res.get("status")
        rows.append({"func": b["func"], "index": b["index"],
                     "status": status,
                     "cost": res.get("cost"), "spec_cost": res.get("spec_cost"),
                     "stage": res.get("stage")})
        if status == "PROVED" and res.get("prog") is not None:
            omap[(b["func"], b["index"])] = {
                "prog": res["prog"], "consts": res["consts"],
                "n_inputs": b["n_inputs"]}
    new_text, rewritten = (rewrite_ll_blocks(text, omap)
                           if omap else (text, []))
    verify = llvm_verify(new_text)
    if verify == "FAIL":
        return text, {"blocks": len(blocks), "proved": len(omap),
                      "rewritten": [], "skipped": skipped, "rows": rows,
                      "verify": "FAIL"}
    if verbose:
        print(f"  ▶ {len(blocks)} bloc(s) pur(s), {len(skipped)} ignoré(s), "
              f"{len(omap)} prouvé(s), {len(rewritten)} réécrit(s), "
              f"verify={verify}")
    return new_text, {"blocks": len(blocks), "proved": len(omap),
                      "rewritten": rewritten, "skipped": skipped,
                      "rows": rows, "verify": verify}


def run_file(path, out=None, max_cost=6, smt_instrs=6, width=64,
             verbose=True):
    """Lit un module, applique la passe, écrit le résultat (atomique)."""
    with open(path, "r", encoding="utf-8") as f:
        text = f.read()
    new_text, report = optimize_module(text, max_cost=max_cost,
                                       smt_instrs=smt_instrs, width=width,
                                       verbose=verbose)
    out = out or (path[:-3] + ".aegis.ll" if path.endswith(".ll")
                  else path + ".aegis.ll")
    if report["verify"] == "FAIL":
        return None, report
    d = os.path.dirname(os.path.abspath(out)) or "."
    os.makedirs(d, exist_ok=True)
    fd, tmp = tempfile.mkstemp(prefix=".aegis_opt_", dir=d)
    try:
        with os.fdopen(fd, "w", encoding="utf-8") as f:
            f.write(new_text)
        os.replace(tmp, out)
    except BaseException:
        if os.path.exists(tmp):
            os.remove(tmp)
        raise
    report["out"] = out
    return out, report


def main(argv=None):
    ap = argparse.ArgumentParser(
        prog="opt-aegis",
        description=("opt-aegis — passe Aegis-bv sur un module LLVM IR "
                     "complet : DAGs purs optimisés et réécrits in-place "
                     "après preuve Lean 4, vérification opt -passes=verify."))
    ap.add_argument("module", help="fichier .ll (module LLVM IR complet)")
    ap.add_argument("--out", default=None, metavar="CHEMIN",
                    help="module réécrit (défaut : <module>.aegis.ll)")
    ap.add_argument("--max-cost", type=int, default=6)
    ap.add_argument("--smt-instrs", type=int, default=6)
    ap.add_argument("--width", type=int, default=64, choices=(8, 16, 32, 64))
    args = ap.parse_args(argv)
    out, report = run_file(args.module, out=args.out,
                           max_cost=args.max_cost,
                           smt_instrs=args.smt_instrs, width=args.width)
    if out is None:
        print(f"✗ opt-aegis : vérification SSA échouée "
              f"(opt -passes=verify) — module original conservé")
        return 2
    print(f"✓ opt-aegis : {out} — {report['proved']}/{report['blocks']} "
          f"bloc(s) prouvé(s), verify={report['verify']}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
