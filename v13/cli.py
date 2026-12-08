"""Aegis-bv V17 — Point d'entrée universel.

Exemples :
  python3 cli.py --expr "(x ^ (x & (x - 1)))" --arity 1
  python3 cli.py --spec "mul:0,4" --consts 0,1,3,73 --max-cost 4
  python3 cli.py --expr "(x + 1)" --width 32
  python3 cli.py --expr "(x * 73)" --free-consts 1
  python3 cli.py --expr "(x + 1) & 0xFF" --demanded auto
  python3 cli.py --wat kernel.wat --out Optimized.lean
  python3 cli.py --scan-file programme.ll      # multi-blocs → Certified_Project.lean

Codes retour : 0 livrable écrit ET re-vérifié ; 2 échec (aucun fichier Lean,
cela ne prouve PAS l'optimalité) ; 3 incohérence de coût ; 4 re-vérification
Lean échouée. Scan : certificats PAR BLOC (∀ entrées du bloc), l'équivalence
du fichier entier n'est pas revendiquée.

V17 : --engine-threads borne les workers Rust par appel ; le scanner le
règle automatiquement à cpu//workers (anti-sur-souscription N×cpu).
"""

import argparse
import json
import os
import re
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from ir import MASK, mask_for, prog_cost, prog_to_lean  # noqa: E402
from lean_judge import build_suite, run_lean, certify_batch  # noqa: E402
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


def _parse_demanded(text):
    if text is None:
        return None
    if text.strip().lower() == "auto":
        return "auto"
    return int(text, 0)


def _run_scan(args):
    """--scan-file : découpe → optimisation parallèle → UNE suite Lean en lot.
    Le livrable n'est écrit que si TOUS les théorèmes de la suite passent.
    V17 : workers Rust bornés à cpu//workers (anti-sur-souscription)."""
    from frontend import scan_file
    import cache as cache_mod
    t0 = time.time()
    out = args.out or "Certified_Project.lean"
    try:
        blocks, skipped = scan_file(args.scan_file)
    except (OSError, ValueError) as e:
        print(f"  ✗ scan impossible : {e}")
        return 2
    print("═" * 70)
    print(f" Aegis-bv SCAN — {args.scan_file} : {len(blocks)} bloc(s) pur(s), "
          f"{len(skipped)} segment(s) ignoré(s)")
    print("═" * 70)
    for s in skipped:
        print(f"  ⚠ ignoré [{s['func']}] : {s['reason']}")
    if not blocks:
        print("  aucun bloc pur certifiable — aucun livrable (cela ne prouve "
              "rien sur le fichier entier).")
        if args.json:
            with open(args.json, "w", encoding="utf-8") as f:
                json.dump({"mode": "scan-file", "blocks": [],
                           "skipped": skipped, "artifact_written": False,
                           "lean_status": "NO_ARTIFACT"}, f, indent=2)
        return 2

    workers = max(1, min(4, os.cpu_count() or 1, len(blocks)))
    per_threads = args.engine_threads or max(1, (os.cpu_count() or 1) // workers)

    def work(b):
        name = "blk_" + re.sub(r"[^\w]", "_", f"{b['func']}_{b['index']}")
        res = optimize(b["prog"], b["consts"], b["n_inputs"], name=name,
                       max_cost=args.max_cost, smt_instrs=args.smt_instrs,
                       use_cache=not args.no_cache, verbose=False,
                       lean="defer", width=64, engine_threads=per_threads)
        return (b, name, res)

    rows = []
    with ThreadPoolExecutor(max_workers=workers) as ex:
        for b, name, res in ex.map(work, blocks):
            rows.append((b, name, res))
            sc = prog_cost(b["prog"])
            print(f"  ▶ {name}  spec={sc}  → {res['status']} "
                  f"coût={res['cost']} étage={res['stage']}")

    entries = []
    for b, name, res in rows:
        if res["status"] == "CANDIDATE":
            entries.append((name, res["targ_lean"], res["cand_lean"],
                            b["n_inputs"]))
        elif res["status"] == "CACHED":
            fp = cache_mod.fingerprint(b["prog"], b["consts"], b["n_inputs"])
            entry = cache_mod._load().get(fp)
            if entry is not None:
                entries.append((name,
                                prog_to_lean(b["prog"], b["consts"],
                                             b["n_inputs"]),
                                prog_to_lean([tuple(p) for p in entry["prog"]],
                                             entry["consts"], b["n_inputs"]),
                                b["n_inputs"]))
    report = {"mode": "scan-file", "skipped": skipped, "blocks": [],
              "artifact_written": False, "lean_status": "NO_ARTIFACT"}
    for b, name, res in rows:
        sc = prog_cost(b["prog"])
        gain = (100 * (1 - res["cost"] / sc)
                if res["cost"] is not None and sc else None)
        report["blocks"].append(
            {"name": name, "func": b["func"], "inputs": b["inputs"],
             "status": res["status"], "spec_cost": sc, "cost": res["cost"],
             "gain_pct": round(gain, 1) if gain is not None else None,
             "stage": res["stage"]})
    if not entries:
        print("  aucun candidat certifié — aucun livrable. Cela ne prouve "
              "PAS que le fichier est optimal.")
        if args.json:
            with open(args.json, "w", encoding="utf-8") as f:
                json.dump(report, f, indent=2, default=str)
        return 2

    out_dir = os.path.dirname(os.path.abspath(out))
    fd, tmp = tempfile.mkstemp(prefix="v17_scan_", suffix=".lean", dir=out_dir)
    os.close(fd)
    try:
        batch, _code, dt = certify_batch(entries, tmp, timeout=900)
        all_ok = all(s == "OK" for s, _, _ in batch.values())
        for name, (st, info, _dt) in batch.items():
            if st != "OK":
                print(f"    ✗ {name} : Lean={st} {str(info)[:200]}")
        if not all_ok:
            print(f"  livrable refusé : suite partielle ({dt:.1f}s) — "
                  "aucun fichier écrit.")
            report["lean_status"] = "PARTIAL"
            if args.json:
                with open(args.json, "w", encoding="utf-8") as f:
                    json.dump(report, f, indent=2, default=str)
            return 4
        os.replace(tmp, out)
        tmp = None
        report["artifact_written"] = True
        report["lean_status"] = "OK"
        report["artifact"] = out
        print(f"  livrable : {out} → OK — {len(entries)} théorèmes certifiés "
              f"en lot ({dt:.1f}s), scan total {time.time() - t0:.1f}s")
        print("  (certificats PAR BLOC ; minimalité non établie ; "
              "équivalence du fichier entier non revendiquée)")
        if args.json:
            with open(args.json, "w", encoding="utf-8") as f:
                json.dump(report, f, indent=2, default=str)
        return 0
    finally:
        if tmp and os.path.exists(tmp):
            os.remove(tmp)


def main(argv=None):
    ap = argparse.ArgumentParser(
        description="Aegis-bv — Superoptimiseur BitVec multi-largeur certifié Lean 4")
    src = ap.add_mutually_exclusive_group(required=True)
    src.add_argument("--expr", help='expression C-like, ex. "(x ^ (x & (x - 1)))"')
    src.add_argument("--spec", help='spec IR, ex. "sub:0,2;and:0,3;xor:0,4"')
    src.add_argument("--wat", help="fichier WebAssembly Text (une fonction)")
    src.add_argument("--ll", help="fichier LLVM IR (une fonction)")
    src.add_argument("--scan-file", help="fichier .ll/.wat COMPLET à scanner par blocs")
    ap.add_argument("--arity", type=int, default=1, choices=(1, 2))
    ap.add_argument("--consts", default="0,1", help="pool de constantes (comma)")
    ap.add_argument("--max-cost", type=int, default=6)
    ap.add_argument("--smt-instrs", type=int, default=6)
    ap.add_argument("--width", type=int, default=64,
                    choices=(8, 16, 32, 64, 128), help="largeur BitVec")
    ap.add_argument("--free-consts", type=int, default=0,
                    help="K constantes magiques libres synthétisées par Bitwuzla")
    ap.add_argument("--demanded", default=None,
                    help='masque demanded-bits (ex. 0xFF) ou "auto"')
    ap.add_argument("--engine-threads", type=int, default=None,
                    help="borne les workers Rust par appel (anti-sur-souscription)")
    ap.add_argument("--name", default=None)
    ap.add_argument("--out", default=None)
    ap.add_argument("--json", default=None, help="rapport JSON")
    ap.add_argument("--no-cache", action="store_true")
    ap.add_argument("--fresh-cache", action="store_true",
                    help="cache temporaire neuf (découverte from scratch)")
    args = ap.parse_args(argv)

    if args.fresh_cache:
        os.environ["V13_CACHE"] = os.path.join(
            tempfile.mkdtemp(prefix="v13_cache_"), "verified_cache.json")
    if args.free_consts < 0 or args.free_consts > 4:
        print("  ✗ --free-consts doit être dans [0, 4]")
        return 2
    if args.engine_threads is not None and args.engine_threads < 1:
        print("  ✗ --engine-threads doit être ≥ 1")
        return 2

    if args.scan_file:
        return _run_scan(args)

    out = args.out or "Optimized.lean"
    mask = mask_for(args.width)
    consts = [int(c, 0) & mask for c in args.consts.split(",") if c.strip()]
    demanded = _parse_demanded(args.demanded)

    if args.expr:
        from frontend import parse_expr
        spec_prog, consts, n_inputs = parse_expr(
            args.expr, args.arity, extra_consts=consts, width=args.width)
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
    print(f" Aegis-bv V17 — {name}  (spéculation IR coût {spec_cost}, "
          f"{n_inputs} entrée(s), BitVec {args.width})")
    print(f" constantes : {consts}")
    print("═" * 70)

    res = optimize(spec_prog, consts, n_inputs, name=name,
                   max_cost=args.max_cost, smt_instrs=args.smt_instrs,
                   use_cache=not args.no_cache, width=args.width,
                   free_consts=args.free_consts, demanded=demanded,
                   engine_threads=args.engine_threads)

    print(f"\nstatut   : {res['status']}")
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

    if res["status"] not in ("PROVED", "CACHED", "CANDIDATE") or res["prog"] is None:
        print(f"  livrable : aucun (statut {res['status']} — pas de preuve à écrire)")
        _write_json(args, name, spec_cost, res, "NO_ARTIFACT", False)
        return 2

    actual_cost = prog_cost(res["prog"])
    if actual_cost != res["cost"]:
        print(f"  ERREUR : coût moteur={res['cost']} mais coût IR={actual_cost}. "
              "Candidat rejeté.")
        _write_json(args, name, spec_cost, res, "COST_MISMATCH", False)
        return 3

    entries = [(
        name,
        prog_to_lean(spec_prog, consts, n_inputs, None, args.width),
        prog_to_lean(res["prog"], res["consts"], n_inputs, None, args.width),
        n_inputs,
        f"coût={actual_cost} étage={res['stage']} width={args.width}",
    )]
    code = build_suite(entries, args.width)

    out_dir = os.path.dirname(os.path.abspath(out))
    fd, tmp_path = tempfile.mkstemp(prefix="v13_check_", suffix=".lean", dir=out_dir)
    os.close(fd)
    try:
        status, info, _ = run_lean(code, tmp_path, n_inputs, keep=True)
        if status != "OK":
            print(f"  livrable refusé : Lean={status} — {str(info)[:300]}")
            _write_json(args, name, spec_cost, res, status, False)
            return 4
        os.replace(tmp_path, out)
        tmp_path = None
        print(f"  livrable : {out} → OK (candidat exact revérifié)")
        _write_json(args, name, spec_cost, res, "OK", True, artifact=out)
        return 0
    finally:
        if tmp_path and os.path.exists(tmp_path):
            os.remove(tmp_path)


if __name__ == "__main__":
    sys.exit(main())
