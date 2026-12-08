"""Aegis-bv V17 — Pipeline CEGIS généraliste : règles apprises + e-graph →
Rust (demanded-bits, pool persistant, avortement précoce) → SMT (constantes
libres, multi-largeur, CEGIS tiède) → juge Lean.

Aucun raccourci codé en dur : les candidats passent TOUS les oracles
(différentiel, équivalence symbolique Bitwuzla, Lean bv_decide + audit
d'axiomes). Le cache ne stocke que du déjà-prouvé et rejoue la preuve.
Après une preuve Lean OK, la règle généralisée est enregistrée dans la base
apprise (egglog-like) — l'apprentissage ne peut jamais casser la preuve.

V17 : `engine_threads` borne les workers Rust par appel (anti-sur-
souscription quand l'appelant parallélise déjà — scanner multi-blocs).
"""

import random
import time

import cache as cache_mod
import engine
from egraph import optimize_ir, record_rule
from ir import (LeanConfig, MASK, SIMD_OPS, base_tests, op_cost,
                parse_spec_ir, prog_on_tests, prog_to_lean, prog_cost,
                prog_demanded_bits)
from lean_judge import certify, run_lean, build_lean
from smt_synth import synthesize_with_consts, symbolic_equiv_ir

DIFF_SEED = 0xC0FFEE
N_RANDOM_TESTS = 256
MAX_CEX_ITER = 16


def _random_tests(n_inputs, n, seed, width=64):
    rng = random.Random(seed)
    out = []
    for _ in range(n):
        x = rng.getrandbits(width)
        y = rng.getrandbits(width) if n_inputs == 2 else 0
        out.append((x, y))
    return out


def diff_check(cand_prog, cand_consts, spec_prog, spec_consts, n_inputs, cexs,
               width=64):
    """Oracle 1 : test différentiel (base + CEX + aléatoire)."""
    tests = base_tests(n_inputs, width) + list(cexs) \
        + _random_tests(n_inputs, N_RANDOM_TESTS, DIFF_SEED, width)
    got = prog_on_tests(cand_prog, cand_consts, n_inputs, tests, width)
    exp = prog_on_tests(spec_prog, spec_consts, n_inputs, tests, width)
    for t, g, e in zip(tests, got, exp):
        if g != e:
            return (t[0], t[1] if n_inputs == 2 else 0)
    return None


def verify_candidate(cand_prog, cand_consts, spec_prog, spec_consts, n_inputs,
                     cexs, width=64):
    """Oracles 1 + 2. Retourne (True, None) ou (False, cex)."""
    cex = diff_check(cand_prog, cand_consts, spec_prog, spec_consts,
                     n_inputs, cexs, width)
    if cex is not None:
        return (False, cex)
    ok, cex = symbolic_equiv_ir(cand_prog, spec_prog, cand_consts, n_inputs,
                                spec_consts=spec_consts, width=width)
    return (ok, cex)


def optimize(spec_prog, consts, n_inputs, name="opt", max_cost=6,
             smt_instrs=6, node_budget=60_000_000, engine_timeout=600,
             smt_time_budget=300, smt_bonus_s=5, use_cache=True, verbose=True,
             lean="inline", width=64, free_consts=0, demanded=None,
             engine_threads=None):
    """Retourne {status: PROVED|FAILED|CACHED|CANDIDATE, cost, spec_cost,
    stage, prog, consts, lean_s, seconds, width}.

    width          : 8/16/32/64/128 (Rust = chemin rapide 64 uniquement).
    free_consts    : K constantes magiques symboliques côté SMT.
    demanded       : None | int (masque) | "auto" (prog_demanded_bits spec).
    engine_threads : borne les workers Rust (None = auto). Le scanner
                     multi-blocs passe cpu//workers pour éviter N×cpu.
    lean="defer"   : oracles 1+2 tranchent, preuve Lean laissée à l'appelant
                     (certify_batch) — le cache n'est alimenté qu'APRÈS preuve.
    """
    t0 = time.time()
    spec_cost = prog_cost(spec_prog)
    fp = cache_mod.fingerprint(spec_prog, consts, n_inputs, width)

    def log(msg):
        if verbose:
            print(f"    {msg}")

    def fail(reason=None):
        if reason:
            log(reason)
        return {"status": "FAILED", "cost": None, "spec_cost": spec_cost,
                "stage": None, "prog": None, "consts": None, "lean": None,
                "lean_s": 0.0, "width": width,
                "seconds": round(time.time() - t0, 1)}

    if width not in (8, 16, 32, 64, 128):
        return fail(f"largeur non supportée : {width}")
    if width != 128 and any(p[0] in SIMD_OPS for p in spec_prog):
        return fail("opérations SIMD réservées à width=128")

    def lean_verify(code, path, arity):
        return run_lean(code, path, arity)

    if use_cache:
        entry = cache_mod.lookup(fp, name, spec_prog, consts, n_inputs,
                                 lean_verify)
        if entry is not None:
            prog = [tuple(p) for p in entry["prog"]]
            log(f"✓ cache ({fp[:12]}) — preuve Lean rejouée en "
                f"{entry.get('replay_s', '?')}s")
            return {"status": "CACHED", "cost": entry["cost"],
                    "spec_cost": spec_cost, "stage": "cache", "prog": prog,
                    "consts": entry["consts"], "lean": entry["lean"],
                    "lean_s": entry.get("replay_s", 0.0), "width": width,
                    "seconds": round(time.time() - t0, 1)}

    cexs = []
    candidates = []

    # ── Étage 0 : règles apprises + e-graph ──
    eg = optimize_ir(spec_prog, consts, n_inputs, width=width)
    if eg is not None:
        p2, c2, cost2 = eg
        log(f"étage e-graph : coût {spec_cost} → {cost2}")
        candidates.append(("egraph", p2, c2, cost2))

    # ── Étage 1 : moteur Rust (64 bits scalaires uniquement) ──
    best_known = min((c for _, _, _, c in candidates), default=None)
    rust_cap = max_cost if best_known is None else min(max_cost, best_known - 1)
    rust_ok = width == 64 and not any(p[0] in SIMD_OPS for p in spec_prog)
    if rust_ok and rust_cap >= 1:
        engine.compile_engine()
        dem = demanded
        if dem == "auto":
            dem = prog_demanded_bits(spec_prog, consts, n_inputs)
            if dem == MASK:
                dem = None
            else:
                log(f"demanded-bits auto : 0x{dem:x}")
        elif isinstance(dem, int):
            dem &= MASK
        prog_r, cost_r, rust_status = engine.run_engine(
            spec_prog, consts, n_inputs, rust_cap, cexs=cexs,
            node_budget=node_budget, retry_noseen=(max_cost <= 4),
            timeout=engine_timeout, demanded=dem, threads=engine_threads)
        if prog_r is not None:
            log(f"étage rust : coût {cost_r}")
            candidates.append(("rust", prog_r, list(consts), cost_r))
        else:
            log(f"étage rust : aucun candidat ({rust_status})")
    elif not rust_ok:
        log(f"étage rust : ignoré (width={width} — chemin e-graph + SMT)")

    # ── Étage 2 : SMT (constantes libres + largeur + CEGIS tiède) ──
    best_known = min((c for _, _, _, c in candidates), default=None)
    smt_cap = smt_instrs if best_known is None else min(smt_instrs, best_known - 1)
    if smt_cap >= 1:
        budget = smt_time_budget if best_known is None \
            else min(smt_time_budget, smt_bonus_s)
        prog_s, consts_s, cost_s, smt_status = synthesize_with_consts(
            spec_prog, consts, n_inputs, max_instrs=smt_cap,
            time_budget=budget, cost_cap=best_known, verbose=verbose,
            free_consts=free_consts, width=width)
        if prog_s is not None and cost_s < spec_cost:
            log(f"étage bitwuzla : coût {cost_s}")
            candidates.append(("bitwuzla", prog_s, consts_s, cost_s))
        elif verbose and smt_status != "NO_CANDIDATE":
            log(f"étage bitwuzla : recherche incomplète ({smt_status})")

    best = None
    targ_lean = cand_lean = None
    for stage, cand, cconsts, cost in sorted(candidates, key=lambda x: x[3]):
        cur_cexs = list(cexs)
        ok = False
        for _ in range(MAX_CEX_ITER):
            ok, cex = verify_candidate(cand, cconsts, spec_prog, consts,
                                       n_inputs, cur_cexs, width)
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
            continue
        cand_lean = prog_to_lean(cand, cconsts, n_inputs, None, width)
        targ_lean = prog_to_lean(spec_prog, consts, n_inputs, None, width)
        if lean == "defer":
            best = {"stage": stage, "prog": cand, "consts": cconsts,
                    "cost": cost,
                    "lean": build_lean(name, targ_lean, cand_lean, n_inputs,
                                       width=width),
                    "lean_s": 0.0}
            break
        status, info, ldt = certify(name, targ_lean, cand_lean, n_inputs,
                                    path=f"v13_{name}.lean", width=width)
        if status == "FAIL":
            cand_lean = prog_to_lean(cand, cconsts, n_inputs,
                                     LeanConfig(use_slt=False, use_sshr=False),
                                     width)
            targ_lean = prog_to_lean(spec_prog, consts, n_inputs,
                                     LeanConfig(use_slt=False, use_sshr=False),
                                     width)
            code = build_lean(name, targ_lean, cand_lean, n_inputs, width=width)
            status, info, ldt2 = run_lean(code, f"v13_{name}.lean", n_inputs)
            ldt += ldt2
        if status == "OK":
            best = {"stage": stage, "prog": cand, "consts": cconsts,
                    "cost": cost,
                    "lean": build_lean(name, targ_lean, cand_lean, n_inputs,
                                       width=width),
                    "lean_s": round(ldt, 1)}
            break
        log(f"✗ Lean {status} : {str(info)[:200]}")
    if best is None:
        return fail()

    if lean == "defer":
        return {"status": "CANDIDATE", "cost": best["cost"],
                "spec_cost": spec_cost, "stage": best["stage"],
                "prog": best["prog"], "consts": best["consts"],
                "lean": best["lean"], "lean_s": 0.0,
                "targ_lean": targ_lean, "cand_lean": cand_lean,
                "width": width, "seconds": round(time.time() - t0, 1)}

    if use_cache:
        cache_mod.store(fp, cache_mod.build_entry(
            name, spec_prog, consts, best["prog"], best["consts"], n_inputs,
            best["lean"], cost=best["cost"], width=width))
    # Apprentissage : UNIQUEMENT après preuve OK — ne casse jamais.
    try:
        record_rule(name, spec_prog, consts, best["prog"], best["consts"],
                    n_inputs, best["lean"], width=width)
    except Exception:
        pass
    return {"status": "PROVED", "cost": best["cost"], "spec_cost": spec_cost,
            "stage": best["stage"], "prog": best["prog"],
            "consts": best["consts"], "lean": best["lean"],
            "lean_s": best["lean_s"], "width": width,
            "seconds": round(time.time() - t0, 1)}


def optimize_expr(spec_text, consts, n_inputs, name="opt", **kw):
    return optimize(parse_spec_ir(spec_text), consts, n_inputs, name=name, **kw)
