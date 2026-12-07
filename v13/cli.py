"""V13 — Point d'entrée universel (chantier 6).

Exemples :
  python3 cli.py --expr "(x ^ (x & (x - 1)))" --arity 1
  python3 cli.py --spec "mul:0,4" --consts 0,1,3,73 --arity 1 --max-cost 4
  python3 cli.py --wat kernel.wat --out Optimized.lean
  python3 cli.py --ll kernel.ll --out Optimized.lean

Codes retour :
  0  livrable écrit ET re-vérifié par Lean sur le candidat exact
  2  aucun candidat certifié trouvé dans le budget (FAILED) — AUCUN fichier
     Lean produit (jamais de théorème tautologique) ; cela ne prouve PAS
     l'optimalité de la fonction
  3  incohérence de coût entre le moteur et l'IR — candidat rejeté
  4  la re-vérification Lean du livrable a échoué — aucun artefact validé

Produit Optimized.lean (théorème(s) bv_decide + audit #print axioms) uniquement
lorsque la preuve repasse sur le candidat exact.
"""

import argparse
import json
import os
import sys
import tempfile
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from ir import MASK, prog_cost, prog_to_lean  # noqa: E402
from lean_judge import build_lean, build_suite, run_lean  # noqa: E402
from pipeline import optimize  # noqa: E402


def _auto_name(spec_prog):
    ops = "+".join(p[0] for p in spec_prog[:3])
    return "v13_" + "".join(ch for ch in ops if ch.isalpha())[:16]


def _write_json(args, name, spec_cost, res, lean_status, artifact_written,
                artifact=None):
    if not args.json:
        return
    payload = {"name": name, "spec_cost": spec_cost,
               "result": {k: v for k, v in res.items() if k != "lean"},
               "lean_status": lean_status,
               "artifact_written": artifact_written}
    if artifact is not None:
        payload["artifact"] = artifact
    with open(args.json, "w", encoding="utf-8") as f:
        json.dump(payload, f, indent=2, default=str)


def main(argv=None):
    ap = argparse.ArgumentParser(description="Superoptimiseur BitVec-64 certifié Lean 4")
    src = ap.add_mutually_exclusive_group(required=True)
    src.add_argument("--expr", help='expression C-like, ex. "(x ^ (x & (x - 1)))"')
    src.add_argument("--spec", help='spec IR, ex. "sub:0,2;and:0,3;xor:0,4"')
    src.add_argument("--wat", help="fichier WebAssembly Text")
    src.add_argument("--ll", help="fichier LLVM IR")
    ap.add_argument("--arity", type=int, default=1, choices=(1, 2))
    ap.add_argument("--consts", default="0,1", help="pool de constantes (comma)")
    ap.add_argument("--max-cost", type=int, default=6)
    ap.add_argument("--smt-instrs", type=int, default=6)
    ap.add_argument("--name", default=None)
    ap.add_argument("--out", default="Optimized.lean")
    ap.add_argument("--json", default=None, help="rapport JSON")
    ap.add_argument("--no-cache", action="store_true")
    ap.add_argument("--fresh-cache", action="store_true",
                    help="cache temporaire neuf (découverte from scratch)")
    args = ap.parse_args(argv)

    if args.fresh_cache:
        os.environ["V13_CACHE"] = os.path.join(
            tempfile.mkdtemp(prefix="v13_cache_"), "verified_cache.json")

    consts = [int(c, 0) & MASK for c in args.consts.split(",") if c.strip()]

    if args.expr:
        from frontend import parse_expr
        spec_prog, consts, n_inputs = parse_expr(
            args.expr, args.arity, extra_consts=consts)
    elif args.spec:
        from ir import parse_spec_ir
        spec_prog = parse_spec_ir(args.spec)
        n_inputs = args.arity
    elif args.wat:
        from frontend import parse_wat
        with open(args.wat) as f:
            spec_prog, consts, n_inputs = parse_wat(f.read())
    else:
        from frontend import parse_ll
        with open(args.ll) as f:
            spec_prog, consts, n_inputs = parse_ll(f.read())

    if 0 not in consts:
        consts = [0] + consts
    if 1 not in consts:
        consts = [consts[0], 1] + consts[1:]

    name = args.name or _auto_name(spec_prog)
    spec_cost = prog_cost(spec_prog)
    print("═" * 70)
    print(f" V13 — {name}  (spéculation IR coût {spec_cost}, {n_inputs} entrée(s))")
    print(f" constantes : {consts}")
    print("═" * 70)

    res = optimize(spec_prog, consts, n_inputs, name=name, max_cost=args.max_cost,
                   smt_instrs=args.smt_instrs, use_cache=not args.no_cache)

    print(f"\n  statut   : {res['status']}")
    if res["status"] in ("PROVED", "CACHED", "CANDIDATE"):
        gain = 100 * (1 - res["cost"] / spec_cost) if spec_cost else 0
        print(f"  coût     : {spec_cost} → {res['cost']}  (-{gain:.0f}%)"
              f"  étage: {res['stage']}")
        print(f"  preuve   : équivalence prouvée (Lean bv_decide {res['lean_s']}s)")
        print("  (minimalité non établie : recherche bornée par budgets)")
    elif res["status"] == "FAILED":
        print("  aucun candidat certifié trouvé dans le budget de recherche.")
        print("  Cela ne prouve PAS que la fonction est optimale.")
    print(f"  temps    : {res['seconds']}s")

    # ── FAILED : aucun livrable, jamais de théorème fabriqué ──
    if res["status"] not in ("PROVED", "CACHED", "CANDIDATE") or res["prog"] is None:
        print(f"  livrable : aucun (statut {res['status']} — pas de preuve à écrire)")
        _write_json(args, name, spec_cost, res, "NO_ARTIFACT", False)
        return 2

    # ── Ne pas faire confiance au coût transmis sans le recalculer ──
    actual_cost = prog_cost(res["prog"])
    if actual_cost != res["cost"]:
        print(f"  ERREUR : coût moteur={res['cost']} mais coût IR={actual_cost}. "
              "Candidat rejeté.")
        _write_json(args, name, spec_cost, res, "COST_MISMATCH", False)
        return 3

    entries = [(
        name,
        prog_to_lean(spec_prog, consts, n_inputs),
        prog_to_lean(res["prog"], res["consts"], n_inputs),
        n_inputs,
        f"coût={actual_cost} étage={res['stage']}",
    )]
    code = build_suite(entries)

    # Écrire dans un temporaire .lean du même dossier ; ne remplacer la cible
    # qu'après un second passage Lean réussi sur le candidat exact.
    out_dir = os.path.dirname(os.path.abspath(args.out))
    fd, tmp_path = tempfile.mkstemp(prefix="v13_check_", suffix=".lean", dir=out_dir)
    os.close(fd)
    try:
        status, info, _ = run_lean(code, tmp_path, n_inputs, keep=True)
        if status != "OK":
            print(f"  livrable refusé : Lean={status} — {str(info)[:300]}")
            _write_json(args, name, spec_cost, res, status, False)
            return 4
        os.replace(tmp_path, args.out)
        tmp_path = None
        print(f"  livrable : {args.out} → OK (candidat exact revérifié)")
        _write_json(args, name, spec_cost, res, "OK", True, artifact=args.out)
        return 0
    finally:
        if tmp_path and os.path.exists(tmp_path):
            os.remove(tmp_path)


if __name__ == "__main__":
    sys.exit(main())
