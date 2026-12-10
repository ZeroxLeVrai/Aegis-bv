"""Aegis-bv — Pipeline CEGIS.

A7 : course parallèle Rust ∥ Bitwuzla quand les deux étages sont utiles ; le
meilleur candidat valide est transmis à Lean. La chaîne d'oracles est
inchangée : différentiel → équivalence symbolique COMPLÈTE → bv_decide + audit.

B3/B4/B5/B6 : esquisse optionnelle, demanded automatique, largeurs prouvées
enregistrées avec la règle, banque de CEX persistante (côté smt_synth).
Le cache ne stocke que du déjà-prouvé et rejoue la preuve à chaque hit.
"""

import os
from functools import lru_cache
import time

import cache as cache_mod
import const_div
import const_mul
import engine
from egraph import optimize_ir, record_rule
from ir import (LeanConfig, MASK, SIMD_OPS, base_tests, op_cost,
                simd_width_ok,
                parse_spec_ir, prog_on_tests, prog_to_lean, prog_cost,
                prog_demanded_bits, prog_latency)
from lean_judge import certify, certify_ex, run_lean, build_lean
from smt_synth import (synthesize_with_consts, symbolic_equiv_ir,
                       symbolic_equiv_ir_status)

DIFF_SEED = 0xC0FFEE
N_RANDOM_TESTS = 256
MAX_CEX_ITER = 16


def _random_tests(n_inputs, n, seed, width=64):
    import random
    rng = random.Random(seed)
    return [(rng.getrandbits(width),
             rng.getrandbits(width) if n_inputs == 2 else 0) for _ in range(n)]


@lru_cache(maxsize=None)
def _diff_tests_cached(n_inputs, width):
    """Vecteurs de test déterministes de `diff_check` (base + aléatoires à
    graine fixe DIFF_SEED), mis en cache immuablement par (entrées, largeur).

    Perf : avant, CHAQUE appel de `diff_check` (oracle 1, exécuté sur chaque
    candidat du pipeline) régénérait 256 `getrandbits` + la liste de base —
    pur gaspillage puisque la graine est fixe et que les vecteurs sont
    bit-à-bit identiques d'un appel à l'autre. Retourne des TUPLES immuables
    : un appelant ne peut pas corrompre le cache."""
    return (tuple(base_tests(n_inputs, width)),
            tuple(_random_tests(n_inputs, N_RANDOM_TESTS, DIFF_SEED, width)))


def diff_check(cand_prog, cand_consts, spec_prog, spec_consts, n_inputs, cexs,
               width=64):
    """Oracle 1 : test différentiel (base + CEX + aléatoire)."""
    tb, tr = _diff_tests_cached(n_inputs, width)
    tests = list(tb) + list(cexs) + list(tr)
    got = prog_on_tests(cand_prog, cand_consts, n_inputs, tests, width)
    exp = prog_on_tests(spec_prog, spec_consts, n_inputs, tests, width)
    for t, g, e in zip(tests, got, exp):
        if g != e:
            return (t[0], t[1] if n_inputs == 2 else 0)
    return None


def verify_candidate(cand_prog, cand_consts, spec_prog, spec_consts, n_inputs,
                     cexs, width=64, timeout_s=300):
    """Oracles 1 + 2. Retourne (True, None) ou (False, cex).

    Si diff_check passe et que Bitwuzla ne tranche pas (UNKNOWN/TIMEOUT —
    p. ex. grosse multiplication), le candidat passe au juge final Lean 4
    bv_decide, qui reste fail-closed : aucun PROVED sans bv_decide +
    #print axioms."""
    cex = diff_check(cand_prog, cand_consts, spec_prog, spec_consts,
                     n_inputs, cexs, width)
    if cex is not None:
        return (False, cex)
    status, cex2 = symbolic_equiv_ir_status(
        cand_prog, spec_prog, cand_consts, n_inputs, timeout_s=timeout_s,
        spec_consts=spec_consts, width=width)
    if status in ("UNKNOWN", "TIMEOUT"):
        return (True, None)
    return (status == "UNSAT", cex2)


def _lean_path(name):
    """Chemin du fichier .lean sans double préfixe (P1.1) : le nom peut
    déjà valoir « aegis_<auto> » (cli._auto_name) — émettre « aegis_ » une
    seule fois, sinon le fichier s'appelle aegis_aegis_udiv.lean."""
    return (name if name.startswith("aegis_") else f"aegis_{name}") + ".lean"


def optimize(spec_prog, consts, n_inputs, name="opt", max_cost=6, smt_instrs=6,
             node_budget=60_000_000, engine_timeout=600, smt_time_budget=300,
             smt_bonus_s=5, use_cache=True, verbose=True, lean="inline",
             width=64, free_consts=0, demanded=None, engine_threads=None,
             race=True, use_sketch=False, rule_widths=None, proof_scope=None,
             fast=False, mca_cpu=None, use_lean_db=False, seen_bits=None,
             proof_mode="auto"):
    """Retourne {status, cost, spec_cost, stage, prog, consts, lean, lean_s,
    seconds, width}.

    A7 race        : Rust ∥ Bitwuzla en parallèle quand les deux sont utiles.
    B3 use_sketch  : verrouille les instructions du candidat e-graph comme
                     esquisse SMT (RESTREINT la recherche SMT — générateur de
                     candidats, jamais une preuve d'absence).
    B5 rule_widths : largeurs réellement prouvées, enregistrées avec la règle.
    """
    t0 = time.time()
    spec_cost = prog_cost(spec_prog)
    spec_latency = prog_latency(spec_prog, consts, n_inputs, width)
    fp = cache_mod.fingerprint(spec_prog, consts, n_inputs, width)

    # V22.2 : suivi des étages pour le diagnostiqueur d'échec (diagnose.py).
    # Aucun effet sur la recherche : simple observation, consommée par
    # diagnose_failure() dans fail() — le statut FAILED reste FAILED.
    stage_stats = {"rust_status": None, "smt_status": None,
                   "fast_skipped": False, "sketch": bool(use_sketch),
                   "max_cost": max_cost, "node_budget": node_budget,
                   "engine_timeout": engine_timeout,
                   "smt_time_budget": smt_time_budget}

    def log(msg):
        if verbose:
            print(f"    {msg}")

    def fail(reason=None):
        if reason:
            log(reason)
        res = {"status": "FAILED", "cost": None, "spec_cost": spec_cost,
               "stage": None, "prog": None, "consts": None, "lean": None,
               "lean_s": 0.0, "latency": None, "spec_latency": spec_latency,
               "width": width, "proof_mode": stage_stats.get("proof_mode"),
               "seconds": round(time.time() - t0, 1)}
        # V22.2 : diagnostic actionnable (ne change JAMAIS le statut).
        try:
            from diagnose import diagnose_failure
            res["diagnosis"] = diagnose_failure(
                spec_prog, consts, n_inputs, width, max_cost, free_consts,
                stage_stats)
        except Exception:
            pass
        return res

    if width not in (8, 16, 32, 64, 128, 256, 512):
        return fail(f"largeur non supportée : {width}")
    # V24 : validité SIMD par (op, largeur) — fail-closed (simd_width_ok).
    for p in spec_prog:
        if p[0] in SIMD_OPS and not simd_width_ok(p[0], width):
            return fail(f"opération {p[0]} invalide à width={width}")

    def lean_verify(code, path, arity):
        return run_lean(code, path, arity)

    if use_cache:
        entry = cache_mod.lookup(fp, name, spec_prog, consts, n_inputs, lean_verify,
                                 width=width)
        if entry is not None:
            log(f"✓ cache ({fp[:12]}) — preuve Lean rejouée en "
                f"{entry.get('replay_s', '?')}s")
            return {"status": "CACHED", "cost": entry["cost"],
                    "spec_cost": spec_cost, "stage": "cache",
                    "prog": [tuple(p) for p in entry["prog"]],
                    "consts": entry["consts"], "lean": entry["lean"],
                    "lean_s": entry.get("replay_s", 0.0),
                    "latency": prog_latency([tuple(p) for p in entry["prog"]],
                                            entry["consts"], n_inputs, width),
                    "spec_latency": spec_latency, "width": width,
                    "seconds": round(time.time() - t0, 1)}

    cexs = []
    candidates = []

    # ── V25.1 : pré-résolution PARALLÈLE des chaînes const-mul (cache V23)
    # — l'e-graph consomme ensuite le mémo processus : 0 subprocess Rust
    # redondant sur constantes déjà vues. Générateur pur : les oracles
    # revalident tout candidat comme avant. ──
    try:
        const_mul.warmup(spec_prog, consts, n_inputs, width=width)
    except Exception:
        pass

    # ── Étage 0 : règles apprises + e-graph (+ fusion sémantique B1) ──
    # Une spec malformée (registre hors portée…) ne doit JAMAIS crasher le
    # pipeline : statut FAILED honnête, comme tout autre échec d'étage.
    try:
        eg = optimize_ir(spec_prog, consts, n_inputs, width=width)
    except Exception as exc:
        return fail(f"erreur e-graph : {type(exc).__name__} : {exc}")
    if eg is not None:
        p2, c2, cost2 = eg
        log(f"étage e-graph : coût {spec_cost} → {cost2}")
        candidates.append(("egraph", p2, c2, cost2))

    # ── Étage constmul : x * C via chaîne add/sub/shl (générateur — les
    # oracles Bitwuzla + Lean revalident le candidat comme les autres) ──
    try:
        cm = const_mul.synthesize(spec_prog, consts, n_inputs, width=width)
    except Exception:
        cm = None
    if cm is not None and cm[2] < spec_cost:
        p3, c3, cost3 = cm
        log(f"étage constmul : coût {cost3}")
        candidates.append(("constmul", p3, c3, cost3))

    # ── V25 : division/modulo par constante (Granlund-Montgomery, HD
    # ch. 10-9) — udiv/urem à diviseur constant → mulhu + shifts/adds.
    # Générateur comme constmul : les oracles revalident intégralement. ──
    try:
        cd = const_div.synthesize(spec_prog, consts, n_inputs, width=width)
    except Exception:
        cd = None
    if cd is not None and cd[2] < spec_cost:
        log(f"étage constdiv : coût {cd[2]}")
        candidates.append(("constdiv", cd[0], cd[1], cd[2]))

    # ── V24.1 : mine d'or formelle Lean 4 (STRICTEMENT opt-in) ──
    # Propose UNIQUEMENT un candidat à l'étage "lean_db" ; il est ensuite
    # intégralement re-vérifié par les oracles habituels (diff_check +
    # Bitwuzla + Lean 4 bv_decide + #print axioms). Jamais de PROVED direct.
    if use_lean_db and spec_cost >= 4:
        try:
            from lean_library import propose_lean_db
            ldb = propose_lean_db(spec_prog, consts, n_inputs, width=width,
                                  use_lean_db=True)
            if ldb is not None and ldb[2] < spec_cost:
                log(f"étage lean_db : coût {ldb[2]}")
                candidates.append(("lean_db", ldb[0], ldb[1], ldb[2]))
        except Exception:
            pass  # étage optionnel : jamais d'impact sur les autres étages

    # V21.3 chantiers 10/11 : découverte lut3/SWAR opt-in (AEGIS_SIMD_SYNTH=1).
    # V24.1 : chemin rapide SIMD étendu — garde `logic` valable en 128/256/512
    # (diff_check puis preuve directe Lean 4 bv_decide, cf. boucle d'oracles).
    if os.environ.get("AEGIS_SIMD_SYNTH") == "1" and width in (128, 256, 512):
        try:
            from lut3_synth import propose_lut3, propose_swar
            for _propose in (propose_lut3, propose_swar):
                try:
                    r = _propose(spec_prog, consts, n_inputs)
                    if r is not None and r[2] < spec_cost:
                        candidates.append(("logic", r[0], r[1], r[2]))
                except (ValueError, KeyError, IndexError):
                    pass  # découverte heuristique : étage ignoré, jamais faux
        except ImportError:
            pass

    best_known = min((c for _, _, _, c in candidates), default=None)
    rust_cap = max_cost if best_known is None else min(max_cost, best_known - 1)
    smt_cap = smt_instrs if best_known is None else min(smt_instrs, best_known - 1)
    # V21.1 chantier 2 : --fast — gain STRICT déjà obtenu à l'étage 0 :
    # on saute la course Rust/SMT et on va directement aux oracles + Lean.
    # La preuve n'est JAMAIS affaiblie (mêmes oracles, même juge, mêmes
    # statuts) ; seule la recherche de candidats MEILLEURS est tronquée.
    if fast and best_known is not None:
        log("mode --fast : gain strict à l'étage 0 — Rust/SMT sautés")
        rust_cap = 0
        smt_cap = 0
        stage_stats["fast_skipped"] = True
    # V21.2b : chemin Rust multi-largeur opt-in (64 bits reste sur V20).
    import os as _osw
    _mw = _osw.environ.get("AEGIS_ENGINE_MULTIWIDTH") == "1"
    rust_ok = (width == 64 or (_mw and width in (8, 16, 32, 128))) \
        and not any(p[0] in SIMD_OPS for p in spec_prog)

    dem = demanded
    if dem == "auto":
        dem = prog_demanded_bits(spec_prog, consts, n_inputs, width)
        if dem == MASK:
            dem = None
        else:
            log(f"demanded-bits auto : 0x{dem:x}")
    elif isinstance(dem, int):
        dem &= MASK

    sketch = None
    if use_sketch and eg is not None:
        sketch = list(eg[0])
        log(f"esquisse SMT : {len(sketch)} instr. verrouillées (e-graph)")

    def rust_job():
        # V24.1 : --retry-noseen autorisé aussi à gros budget (>= 200M nœuds),
        # même à max_cost 5-6 — le moteur Rust borne son passage exact au
        # reliquat du budget global (jamais de dépassement).
        return engine.run_engine(
            spec_prog, consts, n_inputs, rust_cap, cexs=cexs,
            node_budget=node_budget,
            retry_noseen=(max_cost <= 4 or node_budget >= 200_000_000),
            timeout=engine_timeout, demanded=dem, threads=engine_threads,
            seen_bits=seen_bits, width=width)

    def smt_job(cap, budget):
        # V24.1 : fail-soft — Bitwuzla absent (module non installé) n'est pas
        # une erreur du pipeline : l'étage est simplement indisponible. Aucun
        # candidat n'en sort, aucune preuve n'est affaiblie.
        try:
            return synthesize_with_consts(
                spec_prog, consts, n_inputs, max_instrs=cap, time_budget=budget,
                cost_cap=best_known, verbose=verbose, free_consts=free_consts,
                width=width, sketch_prefix=sketch, demanded=dem)
        except ImportError:
            return (None, None, 0, "NO_SMT")

    def take_rust(res):
        prog_r, cost_r, rust_status = res
        stage_stats["rust_status"] = rust_status
        if prog_r is not None:
            log(f"étage rust : coût {cost_r}")
            candidates.append(("rust", prog_r, list(consts), cost_r))
        else:
            log(f"étage rust : aucun candidat ({rust_status})")

    def take_smt(res):
        prog_s, consts_s, cost_s, smt_status = res
        stage_stats["smt_status"] = smt_status
        if prog_s is not None and cost_s < spec_cost:
            log(f"étage bitwuzla : coût {cost_s}")
            candidates.append(("bitwuzla", prog_s, consts_s, cost_s))
        elif verbose and smt_status != "NO_CANDIDATE":
            log(f"étage bitwuzla : recherche incomplète ({smt_status})")

    do_rust = rust_ok and rust_cap >= 1
    do_smt = smt_cap >= 1

    if do_rust and do_smt and race:
        # ── A7 : course parallèle Rust ∥ Bitwuzla ──
        engine.compile_engine()
        log("course parallèle : Rust ∥ Bitwuzla")
        # Un candidat déjà connu (e-graph/constmul) sera certifié quoi qu'il
        # arrive : la course SMT ne cherche qu'à le BATTRE → budget bonus,
        # aligné sur le chemin séquentiel (jamais de preuve affaiblie).
        smt_budget = (smt_time_budget if best_known is None
                      else min(smt_time_budget, smt_bonus_s))
        from concurrent.futures import ThreadPoolExecutor
        with ThreadPoolExecutor(max_workers=2) as ex:
            fr = ex.submit(rust_job)
            fs = ex.submit(smt_job, smt_cap, smt_budget)
            take_rust(fr.result())
            take_smt(fs.result())
    else:
        if do_rust:
            engine.compile_engine()
            take_rust(rust_job())
        elif not rust_ok:
            log(f"étage rust : ignoré (width={width} — chemin e-graph + SMT)")
        if do_smt:
            known = min((c for _, _, _, c in candidates), default=None)
            cap = smt_instrs if known is None else min(smt_instrs, known - 1)
            if cap >= 1:
                budget = smt_time_budget if known is None \
                    else min(smt_time_budget, smt_bonus_s)
                take_smt(smt_job(cap, budget))

    # ── Oracles 1+2 puis juge Lean, du meilleur coût au moins bon ──
    best = None
    targ_lean = cand_lean = None
    # V20 (opt-in AEGIS_LATENCY_TIEBREAK=1) : à COÛT ÉGAL, préférer le DAG au
    # chemin critique le plus court (ILP). Le coût reste la clé PRIMAIRE :
    # aucun candidat plus cher ne passe devant, aucune preuve affaiblie.
    # V24 (--mca-cpu) : modèle de coût matériel RÉEL via llvm-mca en clé de
    # classement prioritaire des candidats valides (block RThroughput puis
    # Total Cycles). Les oracles Bitwuzla + Lean 4 restent les juges finaux
    # à l'identique — ceci ne change QUE l'ordre de présentation. Sans
    # métrique (llvm-mca absent/erreur), repli fail-soft sur le coût abstrait.
    import os as _os
    if mca_cpu:
        try:
            from mca_cost import rank_key_fn
            _mca_key = rank_key_fn(mca_cpu, n_inputs, width)
        except Exception:
            _mca_key = None
    else:
        _mca_key = None
    if _mca_key is not None:
        def cand_key(x):
            return _mca_key(x)
    elif _os.environ.get("AEGIS_LATENCY_TIEBREAK") == "1":
        def cand_key(x):
            return (x[3], prog_latency(x[1], x[2], n_inputs, width))
    else:
        def cand_key(x):
            return x[3]
    for stage, cand, cconsts, cost in sorted(candidates, key=cand_key):
        cur_cexs = list(cexs)
        ok = False
        nfacts = None
        # V23 : preuve rapide 128-bit pour l'étage "logic" (lut3/SWAR).
        # Sur 128 bits, Bitwuzla bit-blasté est très lent alors que Lean 4
        # bv_decide (CaDiCaL) tranche en ~1-2 s. On garde diff_check (272
        # points) comme oracle 1, puis on passe DIRECTEMENT au juge Lean,
        # juge final complet — la chaîne d'oracles n'est pas affaiblie pour
        # autant : tout statut OK reste une preuve Lean intégrale, et les
        # autres étages/largeurs conservent Bitwuzla.
        if width in (128, 256, 512) and stage == "logic":
            cex = diff_check(cand, cconsts, spec_prog, consts,
                             n_inputs, cur_cexs, width)
            if cex is not None:
                if cex not in cur_cexs:
                    log(f"↻ CEX x=0x{cex[0]:016x}")
                continue
            ok = True
        elif stage == "constdiv" \
                or any(p[0] == "mulhu" for p in cand) \
                or any(p[0] in ("udiv", "urem") for p in spec_prog):
            # V25.1 : oracle exact dédié — l'équivalence bit-blastée
            # mulhu-vs-udiv est intractable pour Bitwuzla ET bv_decide dès
            # 32 bits (instances produit 2w bits + diviseur, timeouts
            # mesurés en CI). La chaîne reste fail-closed : diff_check,
            # puis preuve arithmétique EXACTE de chaque réécriture pour
            # tout x < 2^w (condition de Granlund-Montgomery re-checkée +
            # balayage exhaustif ≤ 2^20), puis re-preuve Lean intégrale du
            # théorème (transfert toNat + omega) — Bitwuzla reste un
            # oracle supplémentaire là où il tranche (w ≤ 16). Le chemin
            # s'applique aussi quand une règle mulhu est rejouée par
            # l'e-graph ou quand la spec contient udiv/urem, sinon
            # Bitwuzla bloque au 2e appel.
            cex = diff_check(cand, cconsts, spec_prog, consts,
                             n_inputs, cur_cexs, width)
            if cex is not None:
                if cex not in cur_cexs:
                    log(f"↻ CEX x=0x{cex[0]:016x}")
                continue
            ok = const_div.verify_rewrites_exact(
                spec_prog, consts, cand, cconsts, n_inputs, width)
            if ok:
                nfacts = const_div.lean_nat_facts(
                    spec_prog, consts, n_inputs, width)
            if ok and width <= 16:
                # P0.2 : sur width ≤ 16, verify_rewrites_exact a DÉJÀ prouvé
                # l'équivalence par balayage exhaustif (≤ 2^20 points) — c'est
                # une preuve complète. Bitwuzla est un oracle supplémentaire,
                # pas un juge : un UNKNOWN/TIMEOUT ne doit pas tuer un candidat
                # exhaustivement vérifié (bug constaté : 8/16 bits, candidat
                # coût 9 rejeté avant Lean avec un diagnostic faux). On ne
                # rejette que sur un contre-exemple DÉFINITIF.
                bz_ok, cex2 = symbolic_equiv_ir(
                    cand, spec_prog, cconsts, n_inputs,
                    spec_consts=consts, width=width)
                if not bz_ok and cex2 is not None and cex2 not in cur_cexs:
                    cur_cexs.append(cex2)
                    log(f"↻ CEX Bitwuzla x=0x{cex2[0]:016x}")
                    ok = False
        else:
            for _ in range(MAX_CEX_ITER):
                ok, cex = verify_candidate(
                    cand, cconsts, spec_prog, consts, n_inputs, cur_cexs,
                    width, timeout_s=min(smt_time_budget, 20))
                if ok:
                    break
                if cex is None or cex in cur_cexs:
                    ok = False
                    break
                cur_cexs.append(cex)
                log(f"↻ CEX x=0x{cex[0]:016x}")
        if not ok or cost >= spec_cost:
            continue
        cand_lean = prog_to_lean(cand, cconsts, n_inputs, None, width)
        targ_lean = prog_to_lean(spec_prog, consts, n_inputs, None, width)
        if lean == "defer":
            best = {"stage": stage, "prog": cand, "consts": cconsts, "cost": cost,
                    "lean": build_lean(name, targ_lean, cand_lean, n_inputs,
                                       width=width, nat_facts=nfacts),
                    "lean_s": 0.0}
            break
        if stage == "constdiv":
            # P0.3 : un candidat constdiv a atteint le juge Lean — indispensable
            # au diagnostic PROOF_NOT_ATTEMPTED (8/16 bits) qui doit
            # distinguer « candidat absent » de « preuve non tentée ».
            stage_stats["constdiv_found"] = True
        # P0.1 : certify_ex escalade nat → split → bv quand le kernel Lean
        # rejette la preuve nat pour « deep recursion » — le mode retenu est
        # celui qui a RÉELLEMENT convaincu Lean (fail-closed : CEX jamais
        # escaladé, audit #print axioms inchangé).
        status, info, ldt, nat_mode = certify_ex(
            name, targ_lean, cand_lean, n_inputs,
            path=_lean_path(name), width=width, nat_facts=nfacts,
            proof_mode=proof_mode)
        stage_stats["lean_status"] = status
        stage_stats["lean_info"] = info if isinstance(info, str) else None
        stage_stats["proof_mode"] = nat_mode
        if status == "CEX" and isinstance(info, (tuple, list)) and len(info) >= 2:
            # V24 : remontée CEX Lean → banque persistante (côté smt_synth).
            # Fail-soft : la banque est une optimisation, jamais une obligation.
            try:
                from smt_synth import remember_cex
                remember_cex(width, n_inputs, info)
            except Exception:
                pass
        if status == "FAIL":
            cfg = LeanConfig(use_slt=False, use_sshr=False)
            cand_lean = prog_to_lean(cand, cconsts, n_inputs, cfg, width)
            targ_lean = prog_to_lean(spec_prog, consts, n_inputs, cfg, width)
            code = build_lean(name, targ_lean, cand_lean, n_inputs, width=width,
                              nat_facts=nfacts)
            status, info, ldt2 = run_lean(code, _lean_path(name), n_inputs)
            ldt += ldt2
            stage_stats["lean_status"] = status
            stage_stats["lean_info"] = info if isinstance(info, str) else None
            if status == "CEX" and isinstance(info, (tuple, list)) and len(info) >= 2:
                try:
                    from smt_synth import remember_cex
                    remember_cex(width, n_inputs, info)
                except Exception:
                    pass
        if status == "OK":
            best = {"stage": stage, "prog": cand, "consts": cconsts, "cost": cost,
                    "lean": build_lean(name, targ_lean, cand_lean, n_inputs,
                                       width=width, nat_facts=nfacts,
                                       nat_mode=nat_mode),
                    "lean_s": round(ldt, 1)}
            stage_stats["proof_mode"] = nat_mode
            break
        log(f"✗ Lean {status} : {str(info)[:200]}")

    if best is None:
        return fail()

    if lean == "defer":
        return {"status": "CANDIDATE", "cost": best["cost"],
                "spec_cost": spec_cost, "stage": best["stage"],
                "prog": best["prog"], "consts": best["consts"],
                "lean": best["lean"], "lean_s": 0.0,
                "proof_mode": stage_stats.get("proof_mode"),
                "targ_lean": targ_lean, "cand_lean": cand_lean,
                "latency": prog_latency(best["prog"], best["consts"],
                                        n_inputs, width),
                "spec_latency": spec_latency,
                "width": width, "seconds": round(time.time() - t0, 1)}

    if use_cache:
        cache_mod.store(fp, cache_mod.build_entry(
            name, spec_prog, consts, best["prog"], best["consts"], n_inputs,
            best["lean"], cost=best["cost"], width=width))
    # Apprentissage : UNIQUEMENT après preuve OK — ne casse jamais la preuve.
    try:
        record_rule(name, spec_prog, consts, best["prog"], best["consts"],
                    n_inputs, best["lean"], width=width,
                    widths=rule_widths or [width],
                    proof_scope=proof_scope or "WIDTHS_LEAN_OK")
    except Exception:
        pass
    return {"status": "PROVED", "cost": best["cost"], "spec_cost": spec_cost,
            "stage": best["stage"], "prog": best["prog"],
            "consts": best["consts"], "lean": best["lean"],
            "lean_s": best["lean_s"],
            "proof_mode": stage_stats.get("proof_mode"),
            "latency": prog_latency(best["prog"], best["consts"],
                                    n_inputs, width),
            "spec_latency": spec_latency, "width": width,
            "seconds": round(time.time() - t0, 1)}


def optimize_expr(spec_text, consts, n_inputs, name="opt", **kw):
    return optimize(parse_spec_ir(spec_text), consts, n_inputs, name=name, **kw)
