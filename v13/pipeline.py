"""V13 — Pipeline CEGIS généraliste : e-graph → Rust → SMT → juge Lean.

Aucun raccourci codé en dur : la spec est un programme IR arbitraire, les
candidats passent TOUS les oracles (différentiel, équivalence symbolique
Bitwuzla, Lean 4 bv_decide + audit d'axiomes) avant d'être reportés.
Le cache content-addressed ne stocke que des résultats déjà prouvés et rejoue
la preuve Lean à chaque hit.
"""

import random
import time

import cache as cache_mod
import engine
from egraph import optimize_ir
from ir import (LeanConfig, MASK, base_tests, op_cost, parse_spec_ir,
                prog_on_tests, prog_to_lean, prog_cost)
from lean_judge import certify, run_lean, build_lean
from smt_synth import smt_synthesize, symbolic_equiv_ir

DIFF_SEED = 0xC0FFEE
N_RANDOM_TESTS = 256
MAX_CEX_ITER = 16


def _random_tests(n_inputs, n, seed):
    rng = random.Random(seed)
    out = []
    for _ in range(n):
        x = rng.getrandbits(64)
        y = rng.getrandbits(64) if n_inputs == 2 else 0
        out.append((x, y))
    return out


def diff_check(cand_prog, cand_consts, spec_prog, spec_consts, n_inputs, cexs):
    """Oracle 1 : test différentiel (base + CEX + aléatoire). Retourne un CEX
    ou None. Constantes du candidat et de la spec indépendantes."""
    tests = base_tests(n_inputs) + list(cexs) + _random_tests(n_inputs, N_RANDOM_TESTS, DIFF_SEED)
    got = prog_on_tests(cand_prog, cand_consts, n_inputs, tests)
    exp = prog_on_tests(spec_prog, spec_consts, n_inputs, tests)
    for t, g, e in zip(tests, got, exp):
        if g != e:
            return (t[0], t[1] if n_inputs == 2 else 0)
    return None


def verify_candidate(cand_prog, cand_consts, spec_prog, spec_consts, n_inputs, cexs):
    """Oracles 1 + 2. Retourne (True, None) ou (False, cex)."""
    cex = diff_check(cand_prog, cand_consts, spec_prog, spec_consts, n_inputs, cexs)
    if cex is not None:
        return (False, cex)
    ok, cex = symbolic_equiv_ir(cand_prog, spec_prog, cand_consts, n_inputs,
                                spec_consts=spec_consts)
    return (ok, cex)


def optimize(spec_prog, consts, n_inputs, name="opt", max_cost=6,
             smt_instrs=6, node_budget=60_000_000, engine_timeout=600,
             smt_time_budget=300, smt_bonus_s=5, use_cache=True, verbose=True,
             lean="inline"):
    """Retourne un dict résultat :
    {status: PROVED|FAILED|CACHED|CANDIDATE, cost, spec_cost, stage, prog,
     consts, lean_s, seconds}

    lean="inline" : Oracle 3 (Lean) exécuté ici (défaut).
    lean="defer"  : les oracles 1+2 tranchent, la preuve Lean est retournée
    non exécutée (status CANDIDATE) pour que l'appelant la vérifie en lot
    (certify_batch) — un seul démarrage Lean pour N cibles. Le stockage cache
    est alors laissé à l'appelant APRÈS la preuve (jamais de non-prouvé)."""
    t0 = time.time()
    spec_cost = prog_cost(spec_prog)
    fp = cache_mod.fingerprint(spec_prog, consts, n_inputs)

    def log(msg):
        if verbose:
            print(f"    {msg}")

    def lean_verify(code, path, arity):
        return run_lean(code, path, arity)

    # ── Cache (chantier 3) : hit → preuve liée à la paire, rejeu Lean ──
    if use_cache:
        entry = cache_mod.lookup(fp, name, spec_prog, consts, n_inputs, lean_verify)
        if entry is not None:
            prog = [tuple(p) for p in entry["prog"]]
            log(f"✓ cache ({fp[:12]}) — preuve Lean rejouée en {entry.get('replay_s', '?')}s")
            return {"status": "CACHED", "cost": entry["cost"], "spec_cost": spec_cost,
                    "stage": "cache", "prog": prog, "consts": entry["consts"],
                    "lean": entry["lean"], "lean_s": entry.get("replay_s", 0.0),
                    "seconds": round(time.time() - t0, 1)}

    cexs = []
    candidates = []   # (stage, prog, consts, cost)

    # ── Étage 0 : e-graph (chantier 5) ──
    eg = optimize_ir(spec_prog, consts, n_inputs)
    if eg is not None:
        p2, c2, cost2 = eg
        log(f"étage e-graph : coût {spec_cost} → {cost2}")
        candidates.append(("egraph", p2, c2, cost2))

    # ── Étage 1/1b : moteur Rust — bounded par le meilleur coût connu
    # (aucun programme de coût ≥ best_known n'intéresse l'extraction) ──
    best_known = min((c for _, _, _, c in candidates), default=None)
    rust_cap = max_cost if best_known is None else min(max_cost, best_known - 1)
    engine.compile_engine()
    if rust_cap >= 1:
        prog_r, cost_r, rust_status = engine.run_engine(spec_prog, consts, n_inputs, rust_cap,
                                                        cexs=cexs, node_budget=node_budget,
                                                        retry_noseen=(max_cost <= 4),
                                                        timeout=engine_timeout)
        if prog_r is not None:
            log(f"étage rust : coût {cost_r}")
            candidates.append(("rust", prog_r, list(consts), cost_r))
        else:
            log(f"étage rust : aucun candidat ({rust_status})")

    # ── Étage 2 : synthèse SMT — mêmes bornes de coût saines : longueur ≤
    # best_known − 1 et coût strictement inférieur au meilleur connu. Étage
    # sauté si le plancher (0 ou 1 instr.) est déjà atteint.
    best_known = min((c for _, _, _, c in candidates), default=None)
    smt_cap = smt_instrs if best_known is None else min(smt_instrs, best_known - 1)
    if smt_cap >= 1:
        # Budget complet pour la vraie découverte (aucun candidat) ; petit
        # budget bonus sinon (chasse au strictement-moins-cher via la
        # contrainte de coût du solveur).
        budget = smt_time_budget if best_known is None else min(smt_time_budget, smt_bonus_s)
        prog_s, cost_s, smt_status = smt_synthesize(spec_prog, consts, n_inputs,
                                                    max_instrs=smt_cap,
                                                    time_budget=budget,
                                                    cost_cap=best_known, verbose=verbose)
        if prog_s is not None and cost_s < spec_cost:
            log(f"étage bitwuzla : coût {cost_s}")
            candidates.append(("bitwuzla", prog_s, list(consts), cost_s))
        elif verbose and smt_status != "NO_CANDIDATE":
            log(f"étage bitwuzla : recherche incomplète ({smt_status})")

    best = None
    for stage, cand, cconsts, cost in sorted(candidates, key=lambda x: x[3]):
        cur_cexs = list(cexs)
        for _ in range(MAX_CEX_ITER):
            ok, cex = verify_candidate(cand, cconsts, spec_prog, consts, n_inputs, cur_cexs)
            if ok:
                break
            if cex is None or cex in cur_cexs:
                ok = False
                break
            cur_cexs.append(cex)
            log(f"↻ CEX x=0x{cex[0]:016x}")
        if not ok:
            continue
        if cost >= spec_cost:
            continue  # pas d'optimisation → reporté comme FAILED
        # ── Oracle 3 : Lean (chantier 4 : cfg immuable, repli portable) ──
        cand_lean = prog_to_lean(cand, cconsts, n_inputs)
        targ_lean = prog_to_lean(spec_prog, consts, n_inputs)
        if lean == "defer":
            best = {"stage": stage, "prog": cand, "consts": cconsts, "cost": cost,
                    "lean": build_lean(name, targ_lean, cand_lean, n_inputs),
                    "lean_s": 0.0}
            break
        cfg = LeanConfig()
        status, info, ldt = certify(name, targ_lean, cand_lean, n_inputs,
                                    path=f"v13_{name}.lean")
        if status == "FAIL":
            # repli : styles d'émission portables (LeanConfig immuable)
            cand_lean = prog_to_lean(cand, cconsts, n_inputs,
                                     LeanConfig(use_slt=False, use_sshr=False))
            targ_lean = prog_to_lean(spec_prog, consts, n_inputs,
                                     LeanConfig(use_slt=False, use_sshr=False))
            code = build_lean(name, targ_lean, cand_lean, n_inputs)
            status, info, ldt2 = run_lean(code, f"v13_{name}.lean", n_inputs)
            ldt += ldt2
        if status == "OK":
            best = {"stage": stage, "prog": cand, "consts": cconsts, "cost": cost,
                    "lean": build_lean(name, targ_lean, cand_lean, n_inputs),
                    "lean_s": round(ldt, 1)}
            break
        log(f"✗ Lean {status} : {str(info)[:200]}")
    if best is None:
        return {"status": "FAILED", "cost": None, "spec_cost": spec_cost,
                "stage": None, "prog": None, "consts": None, "lean": None,
                "lean_s": 0.0, "seconds": round(time.time() - t0, 1)}

    if lean == "defer":
        # Aucun stockage cache ici : la preuve n'est pas encore exécutée.
        return {"status": "CANDIDATE", "cost": best["cost"], "spec_cost": spec_cost,
                "stage": best["stage"], "prog": best["prog"], "consts": best["consts"],
                "lean": best["lean"], "lean_s": 0.0,
                "targ_lean": targ_lean, "cand_lean": cand_lean,
                "seconds": round(time.time() - t0, 1)}

    # ── Cache : on ne stocke QUE du déjà-prouvé, lié à la paire ──
    if use_cache:
        cache_mod.store(fp, cache_mod.build_entry(
            name, spec_prog, consts, best["prog"], best["consts"], n_inputs,
            best["lean"], cost=best["cost"]))
    return {"status": "PROVED", "cost": best["cost"], "spec_cost": spec_cost,
            "stage": best["stage"], "prog": best["prog"], "consts": best["consts"],
            "lean": best["lean"], "lean_s": best["lean_s"],
            "seconds": round(time.time() - t0, 1)}


def optimize_expr(spec_text, consts, n_inputs, name="opt", **kw):
    return optimize(parse_spec_ir(spec_text), consts, n_inputs, name=name, **kw)
