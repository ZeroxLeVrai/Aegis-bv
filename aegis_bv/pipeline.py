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
import tempfile
import time

import cache as cache_mod
import const_div
import const_mul
import engine
import perf_trace
import tcb_guard
import uarch_twin
from egraph import optimize_ir, record_rule
from ir import (LeanConfig, MASK, OP_ARITY, SIMD_OPS, EXT_OPS, base_tests, op_cost,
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
    return [tuple(rng.getrandbits(width) for _ in range(n_inputs))
            for _ in range(n)]


def _proven_relevant_inputs(spec_prog, consts, n_inputs, width):
    """(k', non_const, bare_exclu) — témoins différentiels, jamais heuristique.

    k' : nombre d'entrées dont la PERTINENCE est prouvée — un couple de
    vecteurs ne différant QUE par l'entrée i qui change la sortie est un
    témoin irréfutable. L'absence de témoin ne prouve PAS l'irrélevance :
    k' est un minorant SÛR de la dépendance réelle.
    non_const : la sortie prend ≥ 2 valeurs distinctes sur les sondes
    (témoins) — exclut tout candidat CONSTANT.
    bare_exclu : ensemble des i pour lesquels un probe v donne f(v) ≠ v_i —
    exclut le candidat « entrée nue » x_i (f ≡ x_i donnerait f(v) = v_i
    pour tout v sondé)."""
    if n_inputs <= 0:
        return 0, False, frozenset()
    full = (1 << width) - 1
    bases = [(0,) * n_inputs, (full,) * n_inputs,
             (0x0123456789ABCDEF & full,) * n_inputs,
             ((full >> 1) & full,) * n_inputs,
             (0xF0F0F0F0F0F0F0F0 & full,) * n_inputs]
    tests, pairs = [], []
    for i in range(n_inputs):
        for base in bases:
            t1, t2 = list(base), list(base)
            t2[i] = full ^ t2[i]
            pairs.append((i, len(tests), len(tests) + 1))
            tests.append(tuple(t1))
            tests.append(tuple(t2))
    try:
        got = prog_on_tests(spec_prog, consts, n_inputs, tests, width)
    except Exception:
        return 0, False, frozenset()
    rel, bare_exclu = set(), set()
    for inp, a, b in pairs:
        if got[a] != got[b]:
            rel.add(inp)
        if got[a] != tests[a][inp]:
            bare_exclu.add(inp)
        if got[b] != tests[b][inp]:
            bare_exclu.add(inp)
    non_const = len(set(got)) >= 2
    return len(rel), non_const, frozenset(bare_exclu)


def _lower_bound_cost(spec_prog, consts, n_inputs, width):
    """Borne inférieure SÛRE sur le coût de tout candidat équivalent.

    Chaque instruction du IR fusionne au plus 3 registres (select/lut3) :
    un programme à n instructions couvre au plus 2n+1 entrées distinctes,
    donc couvrir k' entrées pertinentes exige n ≥ (k'-1)/2 instructions ;
    chaque op coûte ≥ 1 (OP_COST/EXT_COST) → coût ≥ ⌊k'/2⌋.
    Plancher supplémentaire SÛR à 1 : si la fonction est prouvée non
    constante (≥ 2 valeurs de sortie observées) et que TOUTE entrée est
    prouvée ≠ « entrée nue » (f(v) ≠ v_i observé pour chaque i), alors
    aucun candidat à coût 0 (constante ou entrée nue) ne peut être
    équivalent → coût ≥ 1. Retourne None si le calcul échoue — la borne
    est une OPTIMISATION d'arrêt, jamais un oracle : elle ne doit jamais
    sur-estimer."""
    try:
        if any(OP_ARITY.get(p[0], 2) >= 4 for p in spec_prog):
            return None
        k, non_const, bare_exclu = _proven_relevant_inputs(
            spec_prog, consts, n_inputs, width)
        lb = k // 2
        if (k == 1 and non_const and n_inputs >= 1
                and len(bare_exclu) == n_inputs):
            lb = 1
        return max(0, lb)
    except Exception:
        return None


def _final_minimality(stage_stats):
    """Minimality honnête : borne exacte atteinte > épuisement d'espace >
    borne triviale (coût 1) > inconnu. Jamais de claim absolu."""
    plan = stage_stats.get("search_plan") or {}
    opt = plan.get("optimality", "unknown")
    if opt != "unknown":
        return opt
    if stage_stats.get("space_exhausted"):
        return "space_exhausted"
    return "unknown"


def _anytime_budget_s(override=None):
    """Budget Phase B Anytime (secondes) — AEGIS_ANYTIME_BUDGET, 2.0s par
    défaut, 0 = illimité. `override` (paramètre --exhaustive → 0) prime."""
    if override is not None:
        try:
            v = float(override)
        except (TypeError, ValueError):
            v = 2.0
        return v if v > 0 else 0.0
    try:
        v = float(os.environ.get("AEGIS_ANYTIME_BUDGET", "2.0"))
    except ValueError:
        v = 2.0
    return v if v > 0 else 0.0


def _adaptive_search_plan(spec_prog, width, rust_ok, best_known,
                          rust_cap, smt_cap, fast, candidate_sufficient=False,
                          lower_bound=None):
    """Sélectionne les moteurs réellement utiles avant toute exécution.

    Le plan est une heuristique de ressources, jamais une preuve d'équivalence
    ou d'optimalité. Toute réponse PROVED continue de passer par les oracles
    différentiel, SMT/arithmétique exact et Lean 4.
    """
    ops = tuple(dict.fromkeys(p[0] for p in spec_prog))
    if "udiv" in ops or "urem" in ops:
        family = "constdiv"
        priority = ["constdiv", "egraph", "rust", "smt"]
    elif any(p[0] == "mul" for p in spec_prog):
        family = "constmul"
        priority = ["constmul", "egraph", "rust", "smt"]
    elif any(p[0] in ("shl", "lshr", "and", "or", "xor") for p in spec_prog):
        family = "bitwise"
        priority = ["egraph", "rust", "constmul", "smt"]
    else:
        family = "general"
        priority = ["egraph", "rust", "smt", "constmul"]

    do_rust = bool(rust_ok and rust_cap >= 1)
    do_smt = bool(smt_cap >= 1)
    stopped = []
    optimality = "cost_model_lower_bound" if best_known == 1 else "unknown"
    if fast and best_known is not None:
        stopped.append("fast_known_candidate")
    elif candidate_sufficient:
        do_rust = False
        do_smt = False
        stopped.append("specialized_candidate_available")
    # 0.4.1 — Lower-Bound Early Exit : un candidat au niveau de la borne
    # inférieure est OPTIMAL (aucun programme équivalent ne peut coûter
    # moins — borne prouvée, cf. _lower_bound_cost) : la recherche s'arrête
    # immédiatement, 0 ms de plus.
    if (best_known is not None and lower_bound is not None
            and best_known <= lower_bound):
        do_rust = False
        do_smt = False
        stopped.append(f"lower_bound_{lower_bound}_reached")
        optimality = "proved_optimal_lower_bound"
    if best_known == 1:
        do_rust = False
        do_smt = False
        stopped.append("cost_model_lower_bound_1")
    if not rust_ok:
        stopped.append("rust_width_or_unsupported_ir")

    return {
        "family": family,
        "priority": priority,
        "do_rust": do_rust,
        "do_smt": do_smt,
        "rust_cap": rust_cap if do_rust else 0,
        "smt_cap": smt_cap if do_smt else 0,
        "stopped": stopped,
        "optimality": optimality,
    }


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
            if n_inputs <= 2:
                return (t[0], t[1] if n_inputs == 2 else 0)
            return tuple(t)[:n_inputs]
    return None


def _candidate_key(prog, consts):
    normalized = []
    for inst in prog:
        op = inst[0]
        imm = inst[4] if len(inst) > 4 and (
            op in EXT_OPS or op in ("vextract32", "vinsert32")) else 0
        normalized.append(tuple(inst[:4]) + (imm,))
    return tuple(normalized), tuple(consts)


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
             proof_mode="auto", arch=None, constant_time=False,
             certify_ct=False, secret_inputs=None,
             trust_cache=False, anytime_budget=None, cfg_label=None):
    """Retourne {status, cost, spec_cost, stage, prog, consts, lean, lean_s,
    seconds, width}.

    A7 race        : Rust ∥ Bitwuzla en parallèle quand les deux sont utiles.
    B3 use_sketch  : verrouille les instructions du candidat e-graph comme
                     esquisse SMT (RESTREINT la recherche SMT — générateur de
                     candidats, jamais une preuve d'absence).
    B5 rule_widths : largeurs réellement prouvées, enregistrées avec la règle.
    0.4.3 Anytime  : le mode par défaut EST la cascade Algébrique → Borne
                     inférieure → Rust Anytime (2s, AEGIS_ANYTIME_BUDGET,
                     --exhaustive → illimité) → Lean 4. Arrêt immédiat si
                     la borne inférieure exacte est atteinte
                     (minimality=proved_optimal_lower_bound) ou si Rust
                     épuise l'espace (minimality=space_exhausted). --fast
                     (opt-in) saute la passe Rust/SMT dès qu'un gain
                     d'étage 0 existe ; la preuve n'est JAMAIS affaiblie
                     par ces choix de recherche.

    Matrice des options (0.5.2) — compatibilités et conflits :
      - fast × race/use_sketch/anytime_budget : --fast TRONQUE la
        RECHERCHE (passe Rust/SMT sautée si gain d'étage 0) ; un PROVED
        fast-path est REFUSÉ en mode strict TCB (relancer sans --fast).
      - proof_scope × fast : compatible ; la portée de preuve restreint
        ce qui doit être prouvé, --fast ne fait que sauter des étages.
      - certify_ct × constant_time : certify_ct ADMET un candidat de coût
        ≥ spec (la transformation CT est le livrable) — incompatible avec
        l'objectif de minimisation stricte, à réserver aux specs CT.
      - arch/mca_cpu × AEGIS_UARCH : arch/--mca-cpu forcent le classement
        micro-architectural des candidats PROUVÉS ; AEGIS_UARCH=0 le
        désactive (premier prouvé gagne). N'affecte JAMAIS le juge.
      - use_cache × trust_cache : trust_cache RÉUTILISE un livrable caché
        sans re-certification Lean — à réserver au rejeu local ; en CI,
        garder use_cache seul (re-certification systématique).
      - anytime_budget × engine_timeout : anytime_budget borne le temps
        de recherche Rust (meilleur effort) ; engine_timeout est une
        garde dure. anytime_budget ≤ engine_timeout recommandé.
      - lean="defer" : aucune preuve exécutée (verdict CANDIDATE,
        audits=0) — incompatible avec les statuts PROVED ; le TCB refuse
        un livrable non prouvé en mode strict.
      - seen_bits : largeur d'énumération exhaustive Rust (indépendant de
        Bitwuzla) ; proof_mode/width/free_consts/demanded modulent la
        spécification ou la preuve, jamais l'oracle.
    """
    t0 = time.time()
    spec_cost = prog_cost(spec_prog)
    spec_latency = prog_latency(spec_prog, consts, n_inputs, width)
    # Observabilité TCB : référence du compteur d'audits à l'entrée —
    # un PROVED sorti avec 0 audit depuis t0 serait un bypass (impossible
    # par construction fail-closed, mais on le rend vérifiable, pas cru).
    tcb_audits0 = _tcb_audit_count

    # V22.2 : suivi des étages pour le diagnostiqueur d'échec (diagnose.py).
    # Aucun effet sur la recherche : simple observation, consommée par
    # diagnose_failure() dans fail() — le statut FAILED reste FAILED.
    stage_stats = {"rust_status": None, "smt_status": None,
                   "fast_skipped": False, "sketch": bool(use_sketch),
                   "diff_status": None, "smt_no_strict_gain": False,
                   "strict_refused": False,
                   "max_cost": max_cost, "node_budget": node_budget,
                   "engine_timeout": engine_timeout,
                   "smt_time_budget": smt_time_budget}

    def log(msg):
        if verbose:
            print(f"    {msg}")

    # 0.6.1 — plafond « mur multi-mul 64 bits » : une spec contenant
    # ≥ 2 multiplications par constantes impaires denses (non puissances
    # de 2) fait bloquer Bitwuzla ET le moteur Rust 600 s (profils max /
    # anytime désactivé) avant UNKNOWN/TIMEOUT. On plafonne LES DEUX
    # budgets dans ce cas — les oracles Lean restent inchangés (jamais
    # affaiblis) ; on perd au pire une optimisation, jamais une preuve.
    # 0.6.1 étendu : aussi les chains de bit-twiddling denses (1 mul
    # dense + ≥3 xor/shift, ou ≥5 xor/shift sans mul) — ex. xorshift_mix
    # (1 mul + 6 xor/shift) qui prenait 608 s sans être détecté.
    n_dense_mul = sum(
        1 for p in spec_prog if p[0] == "mul"
        and any(
            (n_inputs <= r < n_inputs + len(consts))
            and (consts[r - n_inputs] & 1) == 1
            and (consts[r - n_inputs] & (consts[r - n_inputs] - 1)) != 0
            for r in (p[1], p[2]) if isinstance(r, int)
        )
    )
    n_xor_shift = sum(
        1 for p in spec_prog if p[0] in ("xor", "and", "or", "shl", "lshr",
                                         "ashr", "rotl", "rotr")
    )
    dense_hard = (n_dense_mul >= 2
                  or (n_dense_mul >= 1 and n_xor_shift >= 3)
                  or n_xor_shift >= 5)
    if width == 64 and dense_hard:
        if smt_time_budget > 15:
            smt_time_budget = 15
            stage_stats["smt_time_budget"] = 15
        if engine_timeout > 60:
            engine_timeout = 60
            stage_stats["engine_timeout"] = 60
        log(f"plafond spec dense : {n_dense_mul} mul dense, "
            f"{n_xor_shift} xor/shift → SMT 15s, Rust 60s")

    def _tcb_gain_pct(cost, spec_cost):
        """Gain relatif pour la ligne [TCB] (reporting comparatif) — 'n/a'
        si la spec coûte 0 (jamais de division par zéro)."""
        if not spec_cost:
            return "n/a"
        return f"{round((cost - spec_cost) * 100 / spec_cost)}%"

    # Motif d'échec lisible pour la ligne [TCB] pipeline (verdict=REJECTED) —
    # émise sur TOUS les FAILED : sans elle, impossible de distinguer « le TCB
    # a intercepté quelque chose » d'un « échec purement pipeline » (review).
    def _tcb_fail_reason():
        if stage_stats.get("strict_refused"):
            return ("strict_fast_path_refused" if stage_stats.get("fast_skipped")
                    else "strict_no_tcb_audit")
        if stage_stats.get("ct_status") == "FAILED":
            return "ct_certificate_failed"
        ls = stage_stats.get("lean_status")
        if ls == "CEX":
            return "lean_cex"
        if ls == "NO_LEAN":
            return "lean_unavailable"
        if ls in ("FAIL", "TIMEOUT"):
            return "lean_" + str(ls).lower()
        if stage_stats.get("smt_no_strict_gain"):
            return "no_strict_gain"
        ss = stage_stats.get("smt_status")
        if ss not in (None, "OK", "FOUND", "NO_CANDIDATE", "NO_SMT"):
            return "smt_incomplete"
        return "no_candidate"

    def fail(reason=None):
        if reason:
            log(reason)
        res = {"status": "FAILED", "cost": None, "spec_cost": spec_cost,
               "stage": None, "prog": None, "consts": None, "lean": None,
               "lean_s": 0.0, "latency": None, "spec_latency": spec_latency,
               "width": width, "proof_mode": stage_stats.get("proof_mode"),
               "minimality": "unknown",
               "seconds": round(time.time() - t0, 1)}
        # V22.2 : diagnostic actionnable (ne change JAMAIS le statut).
        try:
            from diagnose import diagnose_failure
            res["diagnosis"] = diagnose_failure(
                spec_prog, consts, n_inputs, width, max_cost, free_consts,
                stage_stats)
        except Exception:
            pass
        import sys as _sys
        _sys.stderr.write(
            f"[TCB] pipeline {name} | "
            f"{('cfg=' + cfg_label + ' | ') if cfg_label else ''}"
            f"diff={stage_stats.get('diff_status') or 'SKIPPED'} "
            f"rust={stage_stats.get('rust_status') or 'SKIPPED'} "
            f"bz={stage_stats.get('smt_status') or 'SKIPPED'} "
            f"lean={stage_stats.get('lean_status') or 'SKIPPED'} "
            f"| audits={_tcb_audit_count - tcb_audits0} "
            f"| verdict=REJECTED(reason={_tcb_fail_reason()}) "
            f"| t={round(time.time() - t0, 1)}s\n")
        return res

    if width not in (8, 16, 32, 64, 128, 256, 512):
        return fail(f"largeur non supportée : {width}")
    # B2 (review 0.2.0) : fingerprint APRÈS les gardes — cache_mod.fingerprint
    # lèverait sinon une ValueError brute sur une width invalide (trace
    # Python) au lieu du refus propre FAILED + diagnostic + [TCB] pipeline.
    fp = cache_mod.fingerprint(spec_prog, consts, n_inputs, width)
    # V24 : validité SIMD par (op, largeur) — fail-closed (simd_width_ok).
    for p in spec_prog:
        if p[0] in SIMD_OPS and not simd_width_ok(p[0], width):
            return fail(f"opération {p[0]} invalide à width={width}")
    if (constant_time or certify_ct) and any(
            p[0] in ("udiv", "urem") for p in spec_prog):
        return fail("mode constant-time : division/remainder variable interdite")
    # 0.4.7 — synthèse Constant-Time certifiée : --secret-inputs validé
    # fail-closed (un indice hors portée est une erreur d'appel) ; la spec
    # à select est réécrite branchless EN CANDIDAT (le juge re-valide tout,
    # comme les autres étages générateurs).
    if certify_ct:
        for s in (secret_inputs or []):
            if not isinstance(s, int) or not (0 <= s < n_inputs):
                return fail(f"secret-input hors portée : {s!r} "
                            f"(n_inputs={n_inputs})")
    # Ω 0.2.0a0 — intégrité de l'IR spec (fail-closed, après le garde SIMD pour
    # conserver le diagnostic existant sur les ops SIMD hors largeur).
    _tcb_spec = tcb_guard.validate_ir(spec_prog, consts, n_inputs, width)
    stage_stats["tcb_ir_spec"] = _tcb_spec
    if not _tcb_spec["ok"]:
        return fail("tcb_guard IR spec : " + ", ".join(_tcb_spec["codes"]))

    def lean_verify(code, path, arity):
        return run_lean(code, path, arity)

    if use_cache:
        # 0.4.1 — --trust-cache : signature SHA-256 du certificat stocké
        # (cache.cert_sha) au lieu du re-joue Lean systématique. JAMAIS en
        # mode strict TCB : la re-vérification Lean y reste obligatoire.
        trust = bool(trust_cache) and os.environ.get("AEGIS_STRICT_TCB") != "1"
        entry = cache_mod.lookup(fp, name, spec_prog, consts, n_inputs, lean_verify,
                                 width=width, trust=trust)
        if entry is not None and not fast and \
                entry.get("search_mode") != "exhaustive":
            entry = None
        if entry is not None:
            log(f"✓ cache ({fp[:12]}) — preuve Lean rejouée en "
                f"{entry.get('replay_s', '?')}s")
            # C1/C2 (review cache×strict) : un cache hit n'est PAS un angle
            # mort. La garde stricte s'applique AUSSI ici — un PROVED
            # fast-path servi du cache est refusé comme un PROVED fast-path
            # frais — et la ligne [TCB] pipeline est émise, sinon il est
            # impossible de savoir si la garde a tourné ou été sautée.
            # `search_mode` (écrit depuis ce fix) distingue une entrée
            # produite en recherche exhaustive (CACHED_EXHAUSTIVE) d'une
            # entrée fast ; les entrées antérieures n'ont pas ce champ
            # (mode inconnu → refusées en strict, CACHED sinon + mention).
            entry_mode = entry.get("search_mode")
            stage_stats["fast_skipped"] = bool(fast) or entry_mode == "fast"
            stage_stats["diff_status"] = "CACHED"
            stage_stats["lean_status"] = "OK"
            tcb_audits = _tcb_audit_count - tcb_audits0
            stage_stats["tcb_audits"] = tcb_audits
            _strict_reason = _tcb_strict_refusal(stage_stats, tcb_audits)
            if _strict_reason is None and \
                    os.environ.get("AEGIS_STRICT_TCB") == "1" and \
                    entry_mode not in ("fast", "exhaustive"):
                # Entrée sans search_mode (antérieure au champ) : le mode
                # qui a produit la preuve est inconnu — un strict ne peut
                # pas démontrer la chaîne complète, donc il refuse.
                _strict_reason = "strict_cache_mode_unknown"
            if _strict_reason is not None:
                stage_stats["strict_refused"] = True
                return fail("AEGIS_STRICT_TCB : CACHED refusé ("
                            + _strict_reason + ") — supprimer le cache "
                            "(--fresh-cache) ou relancer sans --fast")
            import sys as _sys
            _trusted = bool(entry.get("trusted"))
            _sys.stderr.write(
                f"[TCB] pipeline {name} | "
            f"{('cfg=' + cfg_label + ' | ') if cfg_label else ''}"
                            f"diff=CACHED rust=CACHED bz=CACHED "
                f"lean={'TRUSTED(cert_sha)' if _trusted else 'OK(cached,mode=' + str(entry_mode or 'unknown') + ')'} "
                f"| audits={tcb_audits} "
                f"| verdict={'CACHED_EXHAUSTIVE' if entry_mode == 'exhaustive' else 'CACHED'} "
                f"cost={entry['cost']} (spec={spec_cost}, "
                f"gain={_tcb_gain_pct(entry['cost'], spec_cost)}) "
                f"| t={round(time.time() - t0, 1)}s\n")
            return {"status": "CACHED_EXHAUSTIVE" if entry_mode == "exhaustive"
                    else "CACHED", "cost": entry["cost"],
                    "spec_cost": spec_cost, "stage": "cache",
                    "prog": [tuple(p) for p in entry["prog"]],
                    "consts": entry["consts"], "lean": entry["lean"],
                    "lean_s": entry.get("replay_s", 0.0),
                    "trusted": _trusted,
                    "latency": prog_latency([tuple(p) for p in entry["prog"]],
                                            entry["consts"], n_inputs, width),
                    "spec_latency": spec_latency, "width": width,
                    "minimality": "unknown",
                    "seconds": round(time.time() - t0, 1)}

    cexs = []
    candidates = []

    try:
        from upstream import reduce_polynomial_program
        poly_reduction = reduce_polynomial_program(
            spec_prog, consts, n_inputs, width=width)
    except Exception:
        poly_reduction = None
    if poly_reduction is not None:
        poly_prog, poly_consts, poly_report = poly_reduction
        poly_cost = prog_cost(poly_prog)
        if poly_cost < spec_cost:
            candidates.append(("poly", poly_prog, poly_consts, poly_cost))
            log(f"étage poly : coût {spec_cost} → {poly_cost} "
                f"({poly_report['runs']} run(s))")
            try:
                chained = optimize_ir(poly_prog, poly_consts, n_inputs,
                                      width=width)
            except Exception:
                chained = None
            if chained is not None:
                chained_prog, chained_consts, chained_cost = chained
                if chained_cost < poly_cost:
                    candidates.append(("constmul", chained_prog,
                                       chained_consts, chained_cost))
                    log(f"étage poly → constmul : coût {poly_cost} → "
                        f"{chained_cost}")

    # ── 0.4.7 : étage CT-branchless — la spec à select est réécrite en
    # forme masque arithmétique (générateur : Lean re-prouve l'équivalence
    # comme pour tout autre candidat ; un select qui résiste → aucun
    # candidat ct-safe → FAILED, jamais un PROVED qui fuite). ──
    if certify_ct and any(p[0] == "select" for p in spec_prog):
        try:
            from branchless import force_branchless
            _fb = force_branchless(spec_prog, consts, n_inputs, width)
        except Exception:
            _fb = None
        if _fb is not None:
            _fb_prog, _fb_consts = _fb
            candidates.append(("ct_branchless", _fb_prog, _fb_consts,
                               prog_cost(_fb_prog)))

    # ── Étage 0 : règles apprises + e-graph (+ fusion sémantique B1) ──
    # Une spec malformée (registre hors portée…) ne doit JAMAIS crasher le
    # pipeline : statut FAILED honnête, comme tout autre échec d'étage.
    # L'e-graph pré-résout lui-même les chaînes des mul constants utiles ;
    # le pipeline ne fait pas un second warmup redondant.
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
    specialized_candidate = False
    try:
        cm = const_mul.synthesize(spec_prog, consts, n_inputs, width=width)
    except Exception:
        cm = None
    if cm is not None and cm[2] < spec_cost:
        p3, c3, cost3 = cm
        log(f"étage constmul : coût {cost3}")
        candidates.append(("constmul", p3, c3, cost3))
        specialized_candidate = True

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
        # 0.4.9 : comme constmul, un candidat constdiv à réduction stricte
        # suffit — la course lourde Rust ∥ Bitwuzla est court-circuitée
        # (plan adaptatif « specialized_candidate_available ») et le
        # candidat passe directement à la certification Lean 4.
        specialized_candidate = True

    # ── 0.4.8 : synthèse arithmétique non-linéaire (identités modulaires
    # composées — reconstruction div/mod, réassociation mul, chaînes
    # add/sub constantes). Générateur comme constmul/constdiv : les
    # oracles revalident intégralement ; les cibles udiv/urem basculent
    # automatiquement le juge Lean en toNat + omega (_needs_nat_proof). ──
    try:
        import nonlin_synth
        nl = nonlin_synth.synthesize(spec_prog, consts, n_inputs,
                                     width=width)
    except Exception:
        nl = None
    if nl is not None and nl[2] < spec_cost:
        log(f"étage nonlin : coût {nl[2]}")
        candidates.append(("nonlin", nl[0], nl[1], nl[2]))

    # ── V24.1 : mine d'or formelle Lean 4 (STRICTEMENT opt-in) ──
    # Propose UNIQUEMENT un candidat à l'étage "lean_db" ; il est ensuite
    # intégralement re-vérifié par les oracles habituels (diff_check +
    # Bitwuzla + Lean 4 bv_decide + #print axioms). Jamais de PROVED direct.
    # 0.6.0 (retours Colab) : si l'empreinte canonique de la spec brute rate,
    # on retente sur la forme normalisée par l'e-graph (l'étage 0 fusionne
    # les variantes syntaxiques équivalentes — `+ (0 - t)` vs `- t`,
    # commutativités, absorptions) : le taux de hit O(1) augmente d'autant.
    if use_lean_db and spec_cost >= 4:
        try:
            from lean_library import propose_lean_db
            ldb = propose_lean_db(spec_prog, consts, n_inputs, width=width,
                                  use_lean_db=True)
            if ldb is None and eg is not None:
                ldb = propose_lean_db(eg[0], eg[1], n_inputs, width=width,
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
            from lut3_synth import (propose_cmp_mask, propose_lane_seq,
                                    propose_lut3, propose_swar)
            for _propose in (propose_lut3, propose_swar, propose_lane_seq,
                             propose_cmp_mask):
                try:
                    r = _propose(spec_prog, consts, n_inputs)
                    if r is not None and r[2] < spec_cost:
                        candidates.append(("logic", r[0], r[1], r[2]))
                except (ValueError, KeyError, IndexError):
                    pass  # découverte heuristique : étage ignoré, jamais faux
        except ImportError:
            pass

    best_known = min((c for _, _, _, c in candidates), default=None)
    # 0.4.1 — borne inférieure exacte (Lower-Bound) : k' entrées pertinentes
    # prouvées par témoins ⇒ aucun candidat équivalent ne peut coûter moins
    # que ⌈(k'-1)/2⌉. Si l'étage 0 a DÉJÀ atteint cette borne, la recherche
    # Rust/SMT est mathématiquement inutile (arrêt immédiat).
    lower_bound = _lower_bound_cost(spec_prog, consts, n_inputs, width)
    if lower_bound is not None:
        log(f"borne inférieure : coût ≥ {lower_bound} "
            f"(entrées pertinentes prouvées)")
    # 0.6.1 — court-circuit « déjà optimal » : si la borne inférieure
    # prouvée atteint ou dépasse le coût de la spec ET qu'aucun candidat
    # à gain strict n'a été trouvé aux étages 0, aucune recherche
    # Rust/SMT ne peut produire un gain → arrêt immédiat (no_strict_gain).
    # Évite ~22 s par spec déjà optimale (ex. x+42 : coût 1 = borne 1).
    # En mode --fast, on NE court-circuite PAS : fast tronque la recherche
    # mais le forwarding des CEX à l'engine doit rester observable.
    if (not fast and lower_bound is not None and lower_bound >= spec_cost
            and best_known is None):
        log(f"spec déjà optimale (coût {spec_cost} = borne {lower_bound}) "
            f"— Rust/SMT sautés")
        stage_stats["smt_no_strict_gain"] = True
        stage_stats["rust_status"] = "SKIPPED_OPTIMAL"
        stage_stats["smt_status"] = "SKIPPED_OPTIMAL"
        return fail("no_strict_gain")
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
        # Fail-soft : demanded-bits est une OPTIMISATION de recherche — un
        # calcul impossible retombe sur None (masque complet), jamais un crash.
        try:
            dem = prog_demanded_bits(spec_prog, consts, n_inputs, width)
        except Exception:
            dem = None
        if dem == MASK:
            dem = None
        elif dem is not None:
            log(f"demanded-bits auto : 0x{dem:x}")
        else:
            log("demanded-bits auto : indisponible (masque complet)")
    elif isinstance(dem, int):
        dem &= MASK

    sketch = None
    if use_sketch and eg is not None:
        sketch = list(eg[0])
        log(f"esquisse SMT : {len(sketch)} instr. verrouillées (e-graph)")

    def _traced(label, fn, *args):
        """0.6.2 — attribution de temps par étage (AEGIS_PERF_TRACE=1).
        Observation pure : ne décide de rien, ne masque aucune exception."""
        with perf_trace.span(label):
            return fn(*args)

    def rust_job():
        # V24.1 : --retry-noseen autorisé aussi à gros budget (>= 200M nœuds),
        # même à max_cost 5-6 — le moteur Rust borne son passage exact au
        # reliquat du budget global (jamais de dépassement).
        # 0.4.3 — Anytime par défaut : le passage Rust est BORNÉ (2s par
        # défaut, AEGIS_ANYTIME_BUDGET, --exhaustive → 0 = illimité), avec
        # ou sans candidat d'étage 0. Quand un candidat de coût C existe,
        # la recherche ne cherche qu'à BATTRE C (cap C-1) : épuisement ⇒
        # C optimal dans l'espace ; candidat trouvé ⇒ amélioré avant la
        # preuve Lean 4 finale. --fast (opt-in) saute la passe dès qu'un
        # gain d'étage 0 existe.
        # Fail-soft (review « marche parfois ») : une exception du moteur
        # (compilation rustc, OSError…) ne doit JAMAIS tuer le run — l'étage
        # est un GÉNÉRATEUR de candidats, les oracles revalident tout ; on
        # perd au pire une optimisation, jamais une preuve.
        try:
            timeout_eff = engine_timeout
            if not fast:
                _ab = _anytime_budget_s(anytime_budget)
                if 0 < _ab < timeout_eff:
                    timeout_eff = _ab
            return engine.run_engine(
                spec_prog, consts, n_inputs, rust_cap, cexs=cexs,
                node_budget=node_budget,
                retry_noseen=(max_cost <= 4 or node_budget >= 200_000_000),
                timeout=timeout_eff, demanded=dem, threads=engine_threads,
                seen_bits=seen_bits, width=width)
        except Exception as exc:
            return (None, 0, "CRASH:" + type(exc).__name__)

    def smt_job(cap, budget):
        # V24.1 : fail-soft — Bitwuzla absent (module non installé) n'est pas
        # une erreur du pipeline : l'étage est simplement indisponible. Aucun
        # candidat n'en sort, aucune preuve n'est affaiblie.
        # Fail-soft étendu (review « marche parfois ») : tout crash Bitwuzla
        # (OSError, segfault du binaire, watch-dog) écarte l'étage — jamais
        # un traceback Python à la place d'un statut honnête.
        try:
            return synthesize_with_consts(
                spec_prog, consts, n_inputs, max_instrs=cap, time_budget=budget,
                cost_cap=best_known, verbose=verbose, free_consts=free_consts,
                width=width, sketch_prefix=sketch, demanded=dem)
        except ImportError:
            return (None, None, 0, "NO_SMT")
        except Exception as exc:
            return (None, None, 0, "CRASH:" + type(exc).__name__)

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
        elif prog_s is not None:
            # FOUND mais non strictement meilleur : ce n'est ni un bug ni une
            # « recherche incomplète » — le candidat ne bat pas la spec.
            # Sans cette ligne, FOUND+FAILED était illisible (avg_floor).
            stage_stats["smt_no_strict_gain"] = True
            log(f"étage bitwuzla : candidat trouvé à coût {cost_s} "
                f"(spec : {spec_cost}) — non strictement meilleur, non retenu")
        elif verbose and smt_status != "NO_CANDIDATE":
            log(f"étage bitwuzla : recherche incomplète ({smt_status})")

    adaptive = _adaptive_search_plan(
        spec_prog, width, rust_ok, best_known,
        rust_cap, smt_cap, fast,
        candidate_sufficient=specialized_candidate and arch is None,
        lower_bound=lower_bound)
    rust_cap = adaptive["rust_cap"]
    smt_cap = adaptive["smt_cap"]
    do_rust = adaptive["do_rust"]
    do_smt = adaptive["do_smt"]
    stage_stats["search_plan"] = adaptive
    if adaptive["stopped"]:
        log("plan adaptatif : " + ", ".join(adaptive["stopped"]))
    log("plan adaptatif : famille=" + adaptive["family"] +
        " priorité=" + "→".join(adaptive["priority"]))

    # Fail-soft compilation (review « marche parfois ») : un échec rustc
    # (OOM, disque, concurrence) écarte l'étage Rust — jamais un traceback.
    def _compile_engine_soft():
        try:
            engine.compile_engine()
            return True
        except Exception as exc:
            log(f"étage rust : compilation impossible "
                f"({type(exc).__name__}) — étage écarté")
            return False

    raced = False
    if do_rust and do_smt and race:
        # ── A7 : course parallèle Rust ∥ Bitwuzla ──
        if _compile_engine_soft():
            raced = True
            log("course parallèle : Rust ∥ Bitwuzla")
            # Un candidat déjà connu (e-graph/constmul) sera certifié quoi
            # qu'il arrive : la course SMT ne cherche qu'à le BATTRE →
            # budget bonus, aligné sur le chemin séquentiel (jamais de
            # preuve affaiblie).
            smt_budget = (smt_time_budget if best_known is None
                          else min(smt_time_budget, smt_bonus_s))
            from concurrent.futures import ThreadPoolExecutor
            with ThreadPoolExecutor(max_workers=2) as ex:
                fr = ex.submit(_traced, "rust", rust_job)
                fs = ex.submit(_traced, "smt", smt_job, smt_cap, smt_budget)
                take_rust(fr.result())
                take_smt(fs.result())
        else:
            do_rust = False
    if not raced:
        if do_rust:
            if _compile_engine_soft():
                take_rust(_traced("rust", rust_job))
            else:
                do_rust = False
        elif not rust_ok:
            log(f"étage rust : ignoré (width={width} — chemin e-graph + SMT)")
        if do_smt:
            known = min((c for _, _, _, c in candidates), default=None)
            cap = smt_instrs if known is None else min(smt_instrs, known - 1)
            if cap >= 1:
                budget = smt_time_budget if known is None \
                    else min(smt_time_budget, smt_bonus_s)
                take_smt(_traced("smt", smt_job, cap, budget))

    # ── Oracles 1+2 puis juge Lean, du meilleur coût au moins bon ──
    # 0.4.1 — optimalité dans l'espace : la Phase B Rust a ÉPUISÉ l'espace
    # coût ≤ C-1 sans aucun candidat valide ⇒ rien dans ce périmètre
    # (opérateurs/constantes/profondeur du moteur) ne bat C. Jamais
    # converti en optimalité absolue — claim honnête et scopé.
    if (stage_stats.get("rust_status") == "EXHAUSTED_NO_CANDIDATE"
            and best_known is not None):
        stage_stats["space_exhausted"] = True
    best = None
    # Ω it.3 : candidats PROUVÉS collectés pour le classement uarch (--arch).
    proved_candidates = []
    proved_keys = set()
    proved_semantic_keys = set()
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
    elif arch is not None:
        # 0.4.5 roadmap 5 : cycles réels estimés en clé secondaire
        # (coût primaire inchangé) — le jumeau ne juge jamais, il ordonne.
        _uarch_cycles = _rank_cycles(candidates, n_inputs, width, arch)
        if _uarch_cycles:
            def cand_key(x):
                return (x[3], _uarch_cycles.get(id(x), float("inf")))
        else:
            def cand_key(x):
                return x[3]
    elif _os.environ.get("AEGIS_LATENCY_TIEBREAK") == "1":
        def cand_key(x):
            return (x[3], prog_latency(x[1], x[2], n_inputs, width))
    else:
        def cand_key(x):
            return x[3]
    for stage, cand, cconsts, cost in sorted(candidates, key=cand_key):
        # 0.5.0 : la collecte multi-candidats (sélection uarch) peut
        # présenter le MÊME programme par plusieurs étages (egraph ∥
        # constdiv) — un seul programme = une seule vérification : un
        # doublon n'apporte rien au Top-3 et doublerait les preuves.
        oracle_class = (stage if stage not in
                        ("egraph", "constmul", "rust", "bitwuzla", "lean_db",
                         "poly")
                        else "generic")
        semantic_key = (oracle_class, _candidate_key(cand, cconsts))
        if semantic_key in proved_semantic_keys \
                or (tuple(cand), tuple(cconsts)) in proved_keys:
            continue
        if (constant_time or certify_ct) and any(
                p[0] in ("udiv", "urem") for p in cand):
            log("mode constant-time : candidat à latence variable rejeté")
            continue
        if certify_ct and any(p[0] == "select" for p in cand):
            log("mode certify-ct : candidat à select (branchement) rejeté")
            continue
        # Ω 0.2.0a0 — intégrité TCB du candidat : un IR malformé n'atteint
        # jamais le juge (fail-closed, le candidat est simplement écarté).
        _tcb_cand = tcb_guard.validate_ir(cand, cconsts, n_inputs, width)
        if not _tcb_cand["ok"]:
            log("tcb_guard IR candidat refusé : " + ", ".join(_tcb_cand["codes"]))
            continue
        cur_cexs = list(cexs)

        def _feed_cex(cx):
            # 0.4.9 — boucle CEGIS rapide : un contre-exemple qui réfute un
            # candidat est injecté IMMÉDIATEMENT dans le jeu de tests L1 du
            # moteur Rust (via --cex, en tête des 16 lanes) pour toutes les
            # recherches suivantes — toute une famille de faux candidats
            # est éliminée d'un coup. Oracle, jamais juge : l'injection
            # n'affaiblit aucune preuve (les oracles restent complets).
            if cx is None:
                return
            if cx not in cexs:
                cexs.append(cx)
            if cx not in cur_cexs:
                cur_cexs.append(cx)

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
                _cex_new = cex not in cur_cexs
                _feed_cex(cex)
                if _cex_new:
                    log(f"↻ CEX x=0x{cex[0]:016x}")
                continue
            ok = True
        elif stage == "nonlin":
            # 0.4.8 : identités non-linéaires (reconstruction div/mod,
            # réassociation mul, chaînes add/sub constantes). Oracle 1 =
            # diff_check ; juge final = Lean 4 en arithmétique exacte
            # (toNat + omega automatique pour les cibles udiv/urem via
            # _needs_nat_proof, bv_decide sinon). Bitwuzla est
            # volontairement hors chemin : le bit-blasting mul/div 64
            # bits est exactement le territoire où il explose (timeouts
            # mesurés) — la preuve Lean intégrale reste le juge complet.
            cex = diff_check(cand, cconsts, spec_prog, consts,
                             n_inputs, cur_cexs, width)
            if cex is not None:
                _cex_new = cex not in cur_cexs
                _feed_cex(cex)
                if _cex_new:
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
                _cex_new = cex not in cur_cexs
                _feed_cex(cex)
                if _cex_new:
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
                    _feed_cex(cex2)
                    log(f"↻ CEX Bitwuzla x=0x{cex2[0]:016x}")
                    ok = False
        else:
            for _ in range(MAX_CEX_ITER):
                # Fail-soft oracle (review « marche parfois ») : un crash
                # Bitwuzla pendant la vérification écarte ce CANDIDAT
                # (statuts au pire plus bas — jamais de preuve affaiblie :
                # un candidat non vérifié n'est simplement pas prouvé).
                try:
                    ok, cex = verify_candidate(
                        cand, cconsts, spec_prog, consts, n_inputs, cur_cexs,
                        width, timeout_s=min(smt_time_budget, 20))
                except Exception as exc:
                    ok = False
                    log(f"oracle 1+2 : exception ({type(exc).__name__}) "
                        f"— candidat écarté")
                    break
                if ok:
                    break
                if cex is None or cex in cur_cexs:
                    ok = False
                    break
                _feed_cex(cex)
                log(f"↻ CEX x=0x{cex[0]:016x}")
        # 0.4.7 --certify-ct : le candidat ct_branchless PEUT coûter plus
        # que la spec — la transformation constant-time (select → masque
        # arithmétique, prouvée) est elle-même le livrable ; la refuser
        # reviendrait à refuser toute certification CT de la spec.
        if not ok or (cost >= spec_cost
                      and not (certify_ct and stage == "ct_branchless")):
            continue
        # Le différentiel (diff_check / verify_candidate SMT) a été réellement
        # exercé sur ce candidat : consigné pour la ligne [TCB] pipeline.
        stage_stats["diff_status"] = "OK"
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
        if status == "CEX" and isinstance(info, (tuple, list)) and len(info) >= 1:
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
            if status == "CEX" and isinstance(info, (tuple, list)) and len(info) >= 1:
                try:
                    from smt_synth import remember_cex
                    remember_cex(width, n_inputs, info)
                except Exception:
                    pass
        if status == "OK":
            proved_keys.add((tuple(cand), tuple(cconsts)))
            proved_semantic_keys.add(semantic_key)
            proved = {"stage": stage, "prog": cand, "consts": cconsts, "cost": cost,
                      "lean": build_lean(name, targ_lean, cand_lean, n_inputs,
                                         width=width, nat_facts=nfacts,
                                         nat_mode=nat_mode),
                      "lean_s": round(ldt, 1), "proof_mode": nat_mode}
            # Ω it.3 : le classement micro-architectural n'intervient QU'APRÈS
            # validation complète par la chaîne d'oracles.
            # 0.5.0 : le Top-3 des candidats équivalents (egraph/rust/
            # constmul/smt) est classé par le simulateur micro-architectural
            # (uarch_twin + llvm-mca si disponible) — Block RThroughput le
            # plus faible et latence critique la plus courte, plutôt que le
            # simple nombre d'opcodes IR. Sans --arch, la sélection uarch ne
            # s'applique qu'à partir de DEUX candidats prouvés (un candidat
            # unique : comportement v25 inchangé) ; AEGIS_UARCH=0 restaure
            # « premier prouvé gagne ».
            if os.environ.get("AEGIS_UARCH") == "0":
                best = proved
                stage_stats["proof_mode"] = nat_mode
                break
            proved_candidates.append(proved)
            if len(proved_candidates) >= int(
                    os.environ.get("AEGIS_UARCH_MAX_PROOFS", "3")):
                break
            continue
        log(f"✗ Lean {status} : {str(info)[:200]}")

    if proved_candidates:
        if len(proved_candidates) > 1 or arch is not None:
            best = uarch_select_proved(proved_candidates, spec_prog, consts,
                                       n_inputs, width,
                                       arch or uarch_twin.DEFAULT_ARCH)
        else:
            best = proved_candidates[0]
        stage_stats["proof_mode"] = best.get("proof_mode")
        # P0 0.5.4 (nl048) : la ligne [TCB] PROVED décrit le CANDIDAT
        # retenu — son statut Lean est OK (chaque entrée de
        # proved_candidates a passé certify_ex + audit #print axioms).
        # Sans cette réaffectation, la ligne affiche le statut du DERNIER
        # étage tenté (peut être FAIL pour un candidat suivant refusé) :
        # « verdict=PROVED lean=FAIL » est incohérent et ressemble à une
        # violation fail-closed alors que la preuve du gagnant est saine.
        # Le refus du candidat perdant reste visible dans le log
        # (« ✗ Lean FAIL : … ») et dans lean_info.
        stage_stats["lean_status"] = "OK"

    if best is None:
        return fail()

    if lean == "defer":
        import sys as _sys
        _sys.stderr.write(
            f"[TCB] pipeline {name} | "
            f"{('cfg=' + cfg_label + ' | ') if cfg_label else ''}"
            f"diff={stage_stats.get('diff_status') or 'SKIPPED'} "
            f"rust={stage_stats.get('rust_status') or 'SKIPPED'} "
            f"bz={stage_stats.get('smt_status') or 'SKIPPED'} "
            f"lean=DEFERRED | audits=0 | verdict=CANDIDATE "
            f"cost={best['cost']} (spec={spec_cost}, "
            f"gain={_tcb_gain_pct(best['cost'], spec_cost)}) "
            f"| t={round(time.time() - t0, 1)}s\n")
        return {"status": "CANDIDATE", "cost": best["cost"],
                "spec_cost": spec_cost, "stage": best["stage"],
                "prog": best["prog"], "consts": best["consts"],
                "lean": best["lean"], "lean_s": 0.0,
                "proof_mode": None,
                "minimality": _final_minimality(stage_stats),
                "targ_lean": targ_lean, "cand_lean": cand_lean,
                "latency": prog_latency(best["prog"], best["consts"],
                                        n_inputs, width),
                "spec_latency": spec_latency,
                "width": width, "seconds": round(time.time() - t0, 1)}

    # ── Observabilité TCB (verdict pipeline ≠ verdict TCB) ────────────────
    # Résumé honnête des oracles réellement sollicités. SKIPPED signifie
    # « étage non exécuté » — écrit, pas implicite. Un PROVED avec 0 audit
    # TCB depuis t0 est un bypass : refusé en mode strict.
    # Décision --strict-tcb (documentée dans --help et README) : le mode
    # strict REFUSE un PROVED fast-path (recherche Rust/SMT tronquée par
    # --fast) ET un PROVED sans audit TCB. Le différentiel lui-même
    # (diff_check / verify_candidate) est TOUJOURS exercé sur un candidat
    # prouvé — ce qui est tronqué par --fast, c'est la RECHERCHE de
    # candidats, pas l'oracle ; un PROVED fast-path ne démontre donc pas
    # la chaîne complète et est refusé (relancer sans --fast).
    tcb_audits = _tcb_audit_count - tcb_audits0
    stage_stats["tcb_audits"] = tcb_audits
    _strict_reason = _tcb_strict_refusal(stage_stats, tcb_audits)
    if _strict_reason is not None:
        stage_stats["strict_refused"] = True
        return fail("AEGIS_STRICT_TCB : PROVED refusé (" + _strict_reason +
                    ")" + (" — relancer sans --fast"
                           if _strict_reason == "strict_fast_path_refused"
                           else ""))
    # 0.4.4/0.4.7 — preuve paramétrique ∀ (w : Nat) AUTOMATIQUE :
    # dès que l'identité prouvée est candidate à l'indépendance de largeur
    # (ops en anneau/bit-à-bit purs, constantes < 256), tenter la
    # certification générique (toNat + omega ; simp à réécriture ordonnée
    # pour le bit-à-bit ; puis bv_decide) sous budget court
    # (AEGIS_POLY_BUDGET, 0.5s par défaut). Émission générique
    # (width_sym="w") : les constantes deviennent `(c : BitVec w)` — une
    # identité NON universelle est alors rejetée par Lean (CEX/FAIL), pas
    # mal typée. Fail-soft intégral : un échec (ou lean absent) ne change
    # JAMAIS le statut PROVED déjà acquis — repli silencieux sur la preuve
    # à largeur fixe ; un succès promeut la règle en PARAMETRIC_LEAN_OK
    # (consommée à toute largeur par le e-graph, cf. egraph._rule_widths).
    _poly_scope = None
    if set(p[0] for p in best["prog"]) <= {"add", "sub", "mul", "xor",
                                           "and", "or", "shl"} \
            and all(0 <= c < 256 for c in consts):
        try:
            from lean_judge import PROOF_WIDTHS, certify_polymorphic_ex
            _poly_budget = float(os.environ.get("AEGIS_POLY_BUDGET", "0.5"))
            _t_poly = prog_to_lean(spec_prog, consts, n_inputs, None, width,
                                   width_sym="w")
            _c_poly = prog_to_lean(best["prog"], best["consts"], n_inputs,
                                   None, width, width_sym="w")
            poly_st, _poly_info, poly_mode = certify_polymorphic_ex(
                name, _t_poly, _c_poly, n_inputs,
                path=os.path.join(tempfile.gettempdir(),
                                  f"aegis_poly_{name}.lean"),
                timeout=_poly_budget)
            if poly_st == "OK":
                _poly_scope = poly_mode
                stage_stats["poly_proof"] = poly_mode
        except Exception:
            pass
    # ── 0.4.7 : certificat Constant-Time (--certify-ct) ──────────────────
    # Deux théorèmes Lean en un fichier : équivalence fonctionnelle
    # (bv_decide) + absence STRUCTURELLE de fuite (profil d'opcodes du
    # candidat, rfl). Tout échec (Lean absent, preuve refusée, fuite
    # résiduelle) → fail() : un PROVED qui fuite n'existe pas (fail-closed,
    # jamais de statut PROVED sans certificat CT effectif).
    ct_report = None
    if certify_ct:
        from constant_time import (ct_leaks, ct_opcodes,
                                   certify_ct as _certify_ct)
        _leaks = ct_leaks(best["prog"])
        if _leaks:
            stage_stats["ct_status"] = "FAILED"
            return fail("AEGIS_CT : fuite résiduelle " + str(_leaks))
        try:
            _t_ct = prog_to_lean(spec_prog, consts, n_inputs, None, width)
            _c_ct = prog_to_lean(best["prog"], best["consts"], n_inputs,
                                 None, width)
            _ct_st, _ct_info, _ct_dt = _certify_ct(
                name + "_ct", _t_ct, _c_ct, n_inputs, width=width,
                cand_prog=best["prog"], secret_inputs=secret_inputs,
                path=os.path.join(tempfile.gettempdir(),
                                  f"aegis_ct_{name}.lean"))
        except Exception as exc:
            stage_stats["ct_status"] = "FAILED"
            return fail("AEGIS_CT : erreur certificat : "
                        + f"{type(exc).__name__} : {exc}")
        if _ct_st != "OK":
            stage_stats["ct_status"] = "FAILED"
            return fail("AEGIS_CT : certificat Constant-Time refusé ("
                        + str(_ct_st) + ")")
        ct_report = {"status": "OK", "ops": ct_opcodes(best["prog"]),
                     "secret_inputs": list(secret_inputs or []),
                     "seconds": round(_ct_dt, 3)}
        stage_stats["ct_status"] = "OK"

    if use_cache:
        cache_mod.store(fp, cache_mod.build_entry(
            name, spec_prog, consts, best["prog"], best["consts"], n_inputs,
            best["lean"], cost=best["cost"], width=width,
            search_mode="fast" if fast else "exhaustive"))
    try:
        record_rule(name, spec_prog, consts, best["prog"], best["consts"],
                    n_inputs, best["lean"], width=width,
                    widths=rule_widths or [width],
                    proof_scope=proof_scope or "WIDTHS_LEAN_OK")
    except Exception:
        pass
    if _poly_scope is not None:
        try:
            from lean_judge import PROOF_WIDTHS
            record_rule(name, spec_prog, consts, best["prog"],
                        best["consts"], n_inputs, best["lean"], width=width,
                        widths=list(PROOF_WIDTHS),
                        proof_scope="PARAMETRIC_LEAN_OK")
        except Exception:
            pass
    import sys as _sys
    _sys.stderr.write(
        f"[TCB] pipeline {name} | "
        f"{('cfg=' + cfg_label + ' | ') if cfg_label else ''}"
        f"diff={stage_stats.get('diff_status') or 'SKIPPED'} "
        f"rust={stage_stats.get('rust_status') or 'SKIPPED'} "
        f"bz={stage_stats.get('smt_status') or 'SKIPPED'} "
        f"lean={stage_stats.get('lean_status') or 'OK'} "
        f"| audits={tcb_audits} | verdict=PROVED "
        f"cost={best['cost']} (spec={spec_cost}, "
        f"gain={_tcb_gain_pct(best['cost'], spec_cost)}) "
        f"| t={round(time.time() - t0, 1)}s\n")
    return {"status": "PROVED", "cost": best["cost"], "spec_cost": spec_cost,
            "stage": best["stage"], "prog": best["prog"],
            "consts": best["consts"], "lean": best["lean"],
            "lean_s": best["lean_s"],
            "proof_mode": stage_stats.get("proof_mode"),
            "latency": prog_latency(best["prog"], best["consts"],
                                    n_inputs, width),
            "spec_latency": spec_latency, "width": width,
            "seconds": round(time.time() - t0, 1),
            "minimality": _final_minimality(stage_stats),
            "poly_proof": stage_stats.get("poly_proof"),
            **({"ct": ct_report} if ct_report else {}),
            **({"uarch": uarch_report(spec_prog, consts, best["prog"],
                                      best["consts"], n_inputs, width, arch)}
               if arch else {})}


# ═══════════════════════════════════════════════════════════════════════════
# 0.4.5 roadmap 5 — classement PRÉ-preuve par cycles du jumeau
# micro-architectural (--arch). Ne change QUE l'ordre de présentation des
# candidats (coût primaire, cycles secondaires) : jamais un juge, jamais un
# rejet — fail-soft total (uarch absent/erreur → repli coût abstrait).
# ═══════════════════════════════════════════════════════════════════════════

def _rank_cycles(candidates, n_inputs, width, arch):
    """{id(candidat): cycles} pour le classement pré-preuve (fail-soft)."""
    if not candidates:
        return {}
    max_rank = int(os.environ.get("AEGIS_UARCH_PRE_RANK_MAX", "64"))
    items = candidates[:max(1, max_rank)]
    try:
        rows = uarch_twin.evaluate_bulk(
            [(c[1], c[2], n_inputs, width) for c in items], arch=arch)
    except Exception:
        return {}
    out = {}
    for c, m in zip(items, rows):
        try:
            out[id(c)] = int((m or {}).get("cycles"))
        except (TypeError, ValueError):
            continue
    return out


def uarch_select_proved(proved, spec_prog, consts, n_inputs, width, arch,
                        weights=None):
    """Choisit le meilleur candidat PARMI des candidats déjà prouvés.

    0.5.0 : le classement combine le modèle analytique uarch_twin
    (cycles ≈ Block RThroughput, latence critique) ET, si llvm-mca est
    disponible, les métriques réelles du silicium (fail-soft : sans
    llvm-mca, rien n'est inventé — le modèle analytique seul tranche)."""
    if not proved:
        return None
    items = [(p["prog"], p["consts"], n_inputs, width) for p in proved]
    try:
        rows = uarch_twin.evaluate_bulk(items, arch=arch)
    except Exception:
        return proved[0]
    best, best_key = proved[0], None
    for p, m in zip(proved, rows):
        key = (uarch_twin.score_candidate(m, weights), m.get("asm_sha256") or "")
        # 0.5.0 : llvm-mca réel s'il répond (Block RThroughput, cycles
        # totaux) — clé primaire, analytique en départage. Fail-soft :
        # indisponible → la clé analytique seule décide.
        mca = uarch_twin.refine_with_mca(p["prog"], p["consts"], n_inputs,
                                         width, arch)
        if mca.get("available") and mca.get("metrics"):
            mm = mca["metrics"]
            key = ((mm.get("block_rthroughput", 0), mm.get("total_cycles", 0),)
                   + tuple(key))
        if best_key is None or key < best_key:
            best, best_key = p, key
    return best


def uarch_report(spec_prog, consts, cand_prog, cand_consts, n_inputs, width,
                 arch, weights=None):
    """Mesures avant/après + score + front de Pareto (purement informatif)."""
    try:
        rows = uarch_twin.evaluate_bulk(
            [(spec_prog, consts, n_inputs, width),
             (cand_prog, cand_consts, n_inputs, width)], arch=arch)
    except Exception as exc:
        return {"ok": False, "codes": ["uarch_exception:" + type(exc).__name__]}
    before, after = rows
    payload = {"ok": bool(after.get("ok")), "arch": arch,
               "before": before, "after": after,
               "score_before": uarch_twin.score_candidate(before, weights),
               "score_after": uarch_twin.score_candidate(after, weights),
               "pareto": uarch_twin.pareto_front(
                   [{"name": "spec", "metrics": before},
                    {"name": "cand", "metrics": after}]),
               "model": "analytical_approximation"}
    return payload


def optimize_expr(spec_text, consts, n_inputs, name="opt", **kw):
    return optimize(parse_spec_ir(spec_text), consts, n_inputs, name=name, **kw)


# =====================================================================
# Intégration Omega 0.2.0a0 — orchestrateur méta-cognitif (fail-closed).
# La glue d'adaptation vit ici, pas dans le cœur. Le juge reste la seule
# source de verdict ; l'adaptateur copie les champs, il n'invente rien.
# =====================================================================
import omega_brain as _ob

# ── TCB Guard : audit SYSTÉMATIQUE de chaque preuve Lean + pont omega_brain ──
# Aucun statut n'est jamais promu : les enveloppes ne font que DÉGRADER
# (OK -> FAIL) quand l'artefact ou l'audit d'axiomes est refusé.
# ═══════════════════════════════════════════════════════════════════════════

_tcb_orig_run_lean = run_lean
_tcb_orig_certify_ex = certify_ex
_tcb_hooks_installed = False
_OMEGA_PROOF_DIR = None

# ── Mémo process-local des preuves Lean OK (0.6.6, actif par défaut) ─────
# La réutilisation d'un verdict OK déjà obtenu ET audité dans CE processus
# est active par défaut pour des entrées strictement identiques (même
# théorème Lean construit de façon déterministe). AEGIS_LEAN_MEMO=0 la
# désactive ; AEGIS_STRICT_TCB=1 impose toujours une exécution Lean fraîche.
# Jamais persisté sur disque, jamais de CEX/FAIL/TIMEOUT mémorisés.
# Chaque hit émet sa ligne [TCB] étiquetée `memo_replay` et incrémente le
# compteur d'audits — aucune ligne mensongère, aucun bypass d'enveloppe.
_LEAN_MEMO = {}
_LEAN_MEMO_MAX = 256


def _lean_memo_enabled():
    value = os.environ.get("AEGIS_LEAN_MEMO", "1").strip().lower()
    return (value not in ("", "0", "false", "off", "no")
            and os.environ.get("AEGIS_STRICT_TCB") != "1")


def _lean_memo_key(name, target_lean, cand_lean, arity, width, nat_facts,
                   proof_mode):
    import hashlib
    payload = repr((name, target_lean, cand_lean, arity, width,
                    nat_facts, proof_mode,
                    os.environ.get("AEGIS_PROOF_MODE", "").strip().lower()))
    return hashlib.sha256(payload.encode()).hexdigest()


def _lean_memo_get(key):
    if not _lean_memo_enabled():
        return None
    return _LEAN_MEMO.get(key)


def _lean_memo_put(key, entry):
    if not _lean_memo_enabled():
        return
    if len(_LEAN_MEMO) >= _LEAN_MEMO_MAX:
        _LEAN_MEMO.pop(next(iter(_LEAN_MEMO)))  # FIFO simple
    _LEAN_MEMO[key] = entry


def _lean_proof_variants(name, target_lean, cand_lean, arity, width,
                         nat_facts, mode):
    variants = [build_lean(name, target_lean, cand_lean, arity,
                           width=width, nat_facts=nat_facts, nat_mode=mode)]
    if mode is None:
        variants.append(build_lean(name, target_lean, cand_lean, arity,
                                   width=width, boost=True))
    return variants


def _remove_lean_artifact(path, cleanup):
    if cleanup and os.environ.get("AEGIS_KEEP_LEAN") != "1":
        try:
            if os.path.exists(path):
                os.remove(path)
        except OSError:
            pass


# Contrat d'observabilité TCB : compteur + dernier audit. Sans trace par
# invocation, trois états produisent le même « PROVED » externe —
# (1) TCB exécuté, oracles OK ; (2) fallback silencieux ; (3) bypass.
# Une garantie non observable n'est pas une garantie : chaque appel
def _tcb_strict_refusal(stage_stats, tcb_audits):
    """Mode strict (AEGIS_STRICT_TCB=1 / --strict-tcb) : renvoie le motif de
    refus d'un PROVED, ou None si le PROVED est acceptable.

    Choix documenté (--help, README) : le strict refuse (1) un PROVED sans
    aucun audit TCB depuis l'entrée (bypass d'enveloppe) et (2) un PROVED
    fast-path — la recherche Rust/SMT tronquée par --fast ne démontre pas la
    chaîne différentielle complète. Le différentiel lui-même (diff_check /
    verify_candidate) est toujours exercé sur un candidat prouvé."""
    if os.environ.get("AEGIS_STRICT_TCB") != "1":
        return None
    if stage_stats.get("fast_skipped"):
        return "strict_fast_path_refused"
    if not tcb_audits:
        return "strict_no_tcb_audit"
    return None


# run_lean/certify_ex écrit UNE ligne [TCB] sur stderr (jamais stdout :
# le protocole CLI et les parseurs de tests y restent seuls).
_tcb_audit_count = 0
_tcb_last_audit = None


def _tcb_record_audit(kind, name, lean_status, audit_ok, codes, dt,
                      pending=None, detail=None):
    global _tcb_audit_count, _tcb_last_audit
    _tcb_audit_count += 1
    _tcb_last_audit = {"kind": kind, "name": name, "lean_status": lean_status,
                       "audit_ok": audit_ok, "codes": list(codes or []),
                       "pending": pending, "seconds": round(dt, 3),
                       "detail": detail}
    if pending is not None:
        # Audit NON final (artefact absent/non encore écrit, oracle non
        # exécutable) : ce n'est PAS une décision négative — REJECT est
        # réservé aux verdicts définitifs, sinon un REJECT pré-écriture
        # suivi d'un PROVED légitime ressemble à un bypass (review 0.2.0).
        label = f"{pending}({','.join(codes or []) or 'no_detail'})"
    elif audit_ok is True:
        label = "OK"
    elif audit_ok is False:
        label = "REJECT " + ",".join(codes or [])
    else:
        label = f"SKIP(lean={lean_status})"
    import sys as _sys
    _line = (f"[TCB] {kind} {name} | lean={lean_status} "
             f"| audit={label} | t={dt:.3f}s")
    if audit_ok is True and codes:
        _line += " | codes=" + ",".join(codes)
    if lean_status == "FAIL" and _tcb_last_audit.get("detail"):
        _line += " | " + str(_tcb_last_audit["detail"])[:200]
    _sys.stderr.write(_line + "\n")


def _tcb_ledger():
    """Registre SQLite (WAL) — désactivable par AEGIS_TCB_LEDGER=0."""
    if os.environ.get("AEGIS_TCB_LEDGER") == "0":
        return None
    try:
        return tcb_guard.default_store()
    except Exception:
        return None


def _omega_proof_dir():
    global _OMEGA_PROOF_DIR
    if _OMEGA_PROOF_DIR is None:
        import tempfile as _tf
        _OMEGA_PROOF_DIR = _tf.mkdtemp(prefix="aegis_omega_proofs_")
    return _OMEGA_PROOF_DIR


def _tcb_audit_run_lean(lean_code, path, arity=1, keep=False, timeout=300):
    """Enveloppe auditée de run_lean : hash + axiomes avant toute suppression."""
    keep_eff = bool(keep) or os.environ.get("AEGIS_KEEP_LEAN") == "1"
    status, info, dt = _tcb_orig_run_lean(lean_code, path, arity,
                                          keep=True, timeout=timeout)
    if status == "OK":
        verdict = tcb_guard.audit_lean_proof(
            path, info if isinstance(info, str) else "",
            lean_code=lean_code, store=_tcb_ledger())
        if not verdict["ok"]:
            status = "FAIL"
            info = "tcb_guard proof rejected: " + ",".join(verdict["codes"])
        _tcb_record_audit("run_lean", os.path.basename(path), "OK",
                          verdict["ok"], verdict["codes"], dt)
    else:
        _detail = None
        if status == "FAIL" and isinstance(info, str) and info:
            _detail = " ".join(info.split())[-180:]
        _tcb_record_audit("run_lean", os.path.basename(path), status,
                          None, [], dt, detail=_detail)
    if not keep_eff:
        try:
            if os.path.exists(path):
                os.remove(path)
        except OSError:
            pass
    return status, info, dt


def _replay_lean_memo(key, name, target_lean, cand_lean, arity, path,
                      width, nat_facts, entry, cleanup):
    mode = entry.get("mode")
    artifact = entry.get("artifact")
    info = entry.get("info")
    if not isinstance(artifact, str) or not artifact:
        _LEAN_MEMO.pop(key, None)
        info = "tcb_guard proof rejected: memo_artifact_absent"
        _tcb_record_audit("certify_ex", name, "FAIL", False,
                          ["memo_replay", "artifact_absent"], 0.0,
                          detail=info)
        _remove_lean_artifact(path, cleanup)
        return "FAIL", info, 0.0, mode
    try:
        with open(path, "w", encoding="utf-8") as handle:
            handle.write(artifact)
    except OSError as exc:
        _LEAN_MEMO.pop(key, None)
        info = "memo artifact unavailable: " + str(exc)
        _tcb_record_audit("certify_ex", name, "FAIL", False,
                          ["memo_replay", "artifact_unavailable"], 0.0,
                          detail=info)
        _remove_lean_artifact(path, cleanup)
        return "FAIL", info, 0.0, mode
    try:
        verdict = tcb_guard.audit_lean_proof(
            path, info if isinstance(info, str) else "", theorem=name,
            lean_code=_lean_proof_variants(
                name, target_lean, cand_lean, arity, width, nat_facts, mode),
            width=width, store=_tcb_ledger())
    except Exception as exc:
        verdict = {"ok": False,
                   "codes": ["audit_exception:" + type(exc).__name__]}
    codes = list(verdict.get("codes") or [])
    if "memo_replay" not in codes:
        codes.insert(0, "memo_replay")
    if verdict.get("ok"):
        status = "OK"
    else:
        status = "FAIL"
        info = "tcb_guard proof rejected: " + ",".join(codes)
        _LEAN_MEMO.pop(key, None)
    _tcb_record_audit("certify_ex", name, status, bool(verdict.get("ok")),
                      codes, 0.0, detail=info if status == "FAIL" else None)
    _remove_lean_artifact(path, cleanup)
    return status, info, 0.0, mode


def _tcb_audit_certify_ex(name, target_lean, cand_lean, arity, path=None,
                          timeout=300, width=64, nat_facts=None,
                          proof_mode="auto", cleanup=True):
    """Enveloppe auditée de certify_ex : l'artefact doit être le code exécuté.

    `keep=True` est passé à certify_ex : l'artefact .lean doit SURVIVRE à
    l'exécution pour être hashé par l'audit. L'audit porte sur l'artefact
    RÉELLEMENT soumis à Lean. `cleanup` (défaut : True) décide de la
    suppression POST-audit : cleanup=True supprime l'artefact après audit
    (sauf AEGIS_KEEP_LEAN=1) ; cleanup=False conserve l'artefact.

    0.6.6 — mémo process-local actif par défaut (AEGIS_LEAN_MEMO=0 pour le
    désactiver, hors strict TCB) : un verdict OK déjà obtenu ET audité est
    rejoué sans ré-exécution Lean.
    L'artefact audité est restauré puis ré-audité à chaque hit ; un hit
    sans artefact ou avec un audit refusé devient FAIL. Chaque hit émet
    une ligne [TCB] avec `memo_replay` dans les codes.
    """
    if path is None:
        path = os.path.join(os.getcwd(), f"aegis_{name}.lean")
    memo_key = _lean_memo_key(name, target_lean, cand_lean, arity, width,
                              nat_facts, proof_mode)
    memo_hit = _lean_memo_get(memo_key)
    if memo_hit is not None:
        return _replay_lean_memo(
            memo_key, name, target_lean, cand_lean, arity, path, width,
            nat_facts, memo_hit, cleanup)
    status, info, dt, mode = _tcb_orig_certify_ex(
        name, target_lean, cand_lean, arity, path=path, timeout=timeout,
        width=width, nat_facts=nat_facts, proof_mode=proof_mode, keep=True)
    if status == "OK":
        artifact = None
        if not os.path.isfile(path):
            verdict = {"ok": False, "codes": ["artifact_absent"]}
        else:
            try:
                with open(path, "r", encoding="utf-8") as handle:
                    artifact = handle.read()
            except OSError:
                verdict = {"ok": False, "codes": ["artifact_unreadable"]}
            else:
                try:
                    verdict = tcb_guard.audit_lean_proof(
                        path, info if isinstance(info, str) else "",
                        theorem=name,
                        lean_code=_lean_proof_variants(
                            name, target_lean, cand_lean, arity, width,
                            nat_facts, mode),
                        width=width, store=_tcb_ledger())
                except Exception as exc:
                    verdict = {"ok": False,
                               "codes": ["audit_exception:" + type(exc).__name__]}
        codes = list(verdict.get("codes") or [])
        if not verdict.get("ok"):
            status = "FAIL"
            info = "tcb_guard proof rejected: " + ",".join(codes)
        _tcb_record_audit("certify_ex", name, status, bool(verdict.get("ok")),
                          codes, dt, detail=info if status == "FAIL" else None)
        if status == "OK":
            _lean_memo_put(memo_key, {"info": info, "mode": mode,
                                      "artifact": artifact})
    else:
        detail = None
        if status == "FAIL" and isinstance(info, str) and info:
            detail = " ".join(info.split())[-180:]
        _tcb_record_audit("certify_ex", name, status, None, [], dt,
                          detail=detail)
    _remove_lean_artifact(path, cleanup)
    return status, info, dt, mode


def _install_tcb_hooks():
    """Rebind les noms de module résolus par optimize() — aucun autre edit."""
    global run_lean, certify_ex, _tcb_hooks_installed
    if _tcb_hooks_installed:
        return True
    run_lean = _tcb_audit_run_lean
    certify_ex = _tcb_audit_certify_ex
    _tcb_hooks_installed = True
    return True


_install_tcb_hooks()


# ── Pont omega_brain : enveloppes IR canoniques (5-tuples SSA) ───────────────
def _omega_envelope(prog, consts, n_inputs, width):
    """Candidat Ω = JSON canonique d'une enveloppe IR (texte opaque pour Ω)."""
    return tcb_guard.canonical_json({
        "prog": [list(p) for p in prog], "consts": [int(c) for c in consts],
        "n_inputs": int(n_inputs), "width": int(width)})


def _omega_decode(text):
    """Décode une enveloppe ; lève ValueError sur toute entrée non conforme."""
    import json as _json
    payload = _json.loads(text)
    if not isinstance(payload, dict):
        raise ValueError("envelope_type")
    prog = [tuple(p) for p in payload["prog"]]
    return prog, [int(c) for c in payload["consts"]], \
        int(payload["n_inputs"]), int(payload["width"])


def _omega_diff_176(spec_prog, spec_consts, cand_prog, cand_consts,
                    n_inputs, width):
    """Contrôle différentiel sur EXACTEMENT 176 lanes (16 base + 160 aléatoires)."""
    import random as _random
    base = list(base_tests(n_inputs, width))[:16]
    while len(base) < 16:
        base.append((0,) * n_inputs)
    rng = _random.Random(DIFF_SEED ^ (width * 97) ^ n_inputs)
    lanes = base + [tuple(rng.getrandbits(width) for _ in range(n_inputs))
                    for _ in range(160)]
    got = prog_on_tests(cand_prog, cand_consts, n_inputs, lanes, width)
    exp = prog_on_tests(spec_prog, spec_consts, n_inputs, lanes, width)
    for t, g, e in zip(lanes, got, exp):
        if g != e:
            return False, tuple(t)[:n_inputs]
    return True, None


def _omega_golden_judge(spec_prog, spec_consts, cand_prog, cand_consts,
                        n_inputs, width=64, *, name="omega", timeout_s=120,
                        proof_mode="auto", nat_facts=None):
    """Juge Ω sur IR 5-tuples : diff 176 lanes -> Bitwuzla -> Lean 4 audité.

    Seul ce chemin peut produire un verdict prouvé. Bitwuzla inconclusif
    n'est PAS marqué passed : Ω ne promouvra pas (fail-closed strict).
    """
    source_text = _omega_envelope(spec_prog, spec_consts, n_inputs, width)
    candidate_text = _omega_envelope(cand_prog, cand_consts, n_inputs, width)
    verdict = {
        "status": "REJECTED", "width": width, "lanes": tcb_guard.REQUIRED_LANES,
        "source_sha256": tcb_guard.sha256_text(source_text),
        "candidate_sha256": tcb_guard.sha256_text(candidate_text),
        "diff_check": {"lanes": tcb_guard.REQUIRED_LANES, "passed": False},
        "bitwuzla": {"passed": False, "status": "SKIPPED"},
        "lean": {"passed": False},
    }
    ledger = _tcb_ledger()
    for prog, consts in ((spec_prog, spec_consts), (cand_prog, cand_consts)):
        check = tcb_guard.validate_ir(prog, consts, n_inputs, width)
        if ledger is not None:
            ledger.record_ir(check)
        if not check["ok"]:
            verdict["status"] = "REJECTED"
            verdict["codes"] = check["codes"]
            return verdict

    ok, cex = _omega_diff_176(spec_prog, spec_consts, cand_prog, cand_consts,
                              n_inputs, width)
    verdict["diff_check"]["passed"] = bool(ok)
    if not ok:
        verdict["status"] = "FAILED"
        verdict["counterexample"] = list(cex) if cex is not None else None
        return verdict

    try:
        smt_status, smt_cex = symbolic_equiv_ir_status(
            cand_prog, spec_prog, cand_consts, n_inputs,
            timeout_s=max(1, int(timeout_s)), spec_consts=spec_consts,
            width=width)
    except Exception as exc:
        smt_status, smt_cex = "CRASH", None
        verdict["smt_error"] = type(exc).__name__
    verdict["bitwuzla"] = {"passed": smt_status == "UNSAT", "status": smt_status}
    if smt_status == "SAT":
        verdict["status"] = "FAILED"
        verdict["counterexample"] = list(smt_cex) if smt_cex is not None else None
        return verdict

    targ_lean = prog_to_lean(spec_prog, spec_consts, n_inputs, None, width)
    cand_lean = prog_to_lean(cand_prog, cand_consts, n_inputs, None, width)
    path = os.path.join(_omega_proof_dir(), f"aegis_{name}.lean")
    status, info, dt, mode = certify_ex(
        name, targ_lean, cand_lean, n_inputs, path=path,
        timeout=max(30, int(timeout_s)), width=width, nat_facts=nat_facts,
        proof_mode=proof_mode, cleanup=False)
    if status != "OK":
        verdict["status"] = "FAILED" if status in ("FAIL", "CEX") else "UNKNOWN"
        verdict["lean"] = {"passed": False, "status": status}
        return verdict

    variants = [build_lean(name, targ_lean, cand_lean, n_inputs, width=width,
                           nat_facts=nat_facts, nat_mode=mode)]
    if mode is None:
        variants.append(build_lean(name, targ_lean, cand_lean, n_inputs,
                                   width=width, boost=True))
    audit = tcb_guard.audit_lean_proof(
        path, info if isinstance(info, str) else "", theorem=name,
        lean_code=variants, width=width, store=ledger)
    if not audit["ok"]:
        verdict["status"] = "FAILED"
        verdict["lean"] = {"passed": False, "codes": audit["codes"]}
        return verdict

    verdict["status"] = "PROVED"
    verdict["lean"] = {
        "passed": True, "kind": "toNat_omega" if mode in ("nat", "split") else "bv_decide",
        "sorry_free": True, "axioms": audit["axioms"], "proof_path": path,
        "proof_sha256": audit["sha256"], "proof_mode": mode, "seconds": round(dt, 3),
    }
    return verdict


def _omega_judge_text(source, candidate, width):
    """Adaptateur au contrat omega_brain (texte -> IR -> juge -> verdict)."""
    try:
        spec, sc, n, w = _omega_decode(source)
        cand, cc, cn, cw = _omega_decode(candidate)
    except (ValueError, KeyError, TypeError, IndexError):
        return {"status": "REJECTED", "width": width, "codes": ["envelope_invalid"]}
    if w != width or cw != width or n != cn:
        return {"status": "REJECTED", "width": width, "codes": ["envelope_scope"]}
    return _omega_golden_judge(spec, sc, cand, cc, n, width)


# ── Adaptateurs des générateurs aux VRAIES signatures du dépôt ───────────────
def _omega_gen_egraph(source, width, limit, rng, hints):
    spec, consts, n, w = _omega_decode(source)
    got = optimize_ir(spec, consts, n, width=w)
    if got is None:
        return []
    prog, cconsts, cost = got
    if cost >= prog_cost(spec):
        return []
    return [_omega_envelope(prog, cconsts, n, w)]


def _omega_gen_smt(source, width, limit, rng, hints):
    spec, consts, n, w = _omega_decode(source)
    budget = int((hints or {}).get("smt_budget", 30))
    free = int((hints or {}).get("free_consts", 0))
    try:
        prog, cconsts, cost, status = synthesize_with_consts(
            spec, consts, n, max_instrs=max(1, min(int(limit), 6)),
            time_budget=budget, free_consts=free, width=w, verbose=False)
    except ImportError:
        return []
    if prog is None or cost >= prog_cost(spec):
        return []
    return [_omega_envelope(prog, cconsts, n, w)]


def _omega_gen_sliced(source, width, limit, rng, hints):
    from slicer import slice_prog, reassemble
    spec, consts, n, w = _omega_decode(source)
    slices = slice_prog(spec, consts, n, max_ops=3)
    changed = False
    for s in slices:
        got = optimize_ir(s["prog"], s["consts"], s["n_inputs"], width=w)
        if got is not None and got[2] < prog_cost(s["prog"]):
            s["prog"], s["consts"] = got[0], got[1]
            changed = True
    if not changed:
        return []
    prog, cconsts = reassemble(slices, consts, n)
    if prog_cost(prog) >= prog_cost(spec):
        return []
    return [_omega_envelope(prog, cconsts, n, w)]


def _omega_gen_ai(source, width, limit, rng, hints):
    try:
        from .ai_propose import propose
    except ImportError:
        from ai_propose import propose
    spec, consts, n, w = _omega_decode(source)
    report = propose(spec, consts, n, w, limit=limit,
                     command=os.environ.get("AEGIS_AI_COMMAND"))
    return [_omega_envelope(candidate["prog"], candidate["consts"], n, w)
            for candidate in report.get("candidates", [])]


def _omega_diagnose(source, width):
    from diagnose import diagnose_failure
    try:
        spec, consts, n, w = _omega_decode(source)
    except (ValueError, KeyError, TypeError, IndexError):
        return {"codes": [], "hints": {}}
    diag = diagnose_failure(spec, consts, n, w, max(1, prog_cost(spec)), 0, {})
    code = diag.get("code")
    return {"codes": [code] if code else [],
            "hints": {"hint_key": diag.get("hint_key"),
                      "suggestion": diag.get("suggestion"),
                      "free_consts": 1 if code == "MISSING_MAGIC_CONST" else 0}}


def _omega_slicer(source, width):
    from slicer import slice_prog
    try:
        spec, consts, n, w = _omega_decode(source)
    except (ValueError, KeyError, TypeError, IndexError):
        return []
    return [_omega_envelope(s["prog"], s["consts"], s["n_inputs"], w)
            for s in slice_prog(spec, consts, n, max_ops=3)]


def run_omega_brain(source_ir, width, *, max_rounds=None, max_candidates=None,
                    max_wall_seconds=None, memory_path=None, seed=0):
    """Contrat CLI : texte source (enveloppe JSON) -> rapport Ω fail-closed.

    La sortie est systématiquement re-vérifiée par tcb_guard : un rapport
    « PROVED » dont l'évidence ne tient pas est DÉGRADÉ en NOT_PROVED
    (jamais l'inverse) et l'audit est historisé dans le registre.
    """
    base = _ob.BrainBudget()
    overrides = {}
    if max_rounds is not None:
        overrides["max_rounds"] = max_rounds
    if max_candidates is not None:
        overrides["max_candidates"] = max_candidates
    if max_wall_seconds is not None:
        overrides["max_wall_seconds"] = max_wall_seconds
    budget, _ = _ob.budget_from_mapping(overrides, base)
    generators = {"egraph": _omega_gen_egraph, "smt": _omega_gen_smt,
                  "sliced": _omega_gen_sliced}
    if os.environ.get("AEGIS_AI_COMMAND"):
        generators["ai"] = _omega_gen_ai
    adapters = _ob.AdapterSet(
        judge=_omega_judge_text, generators=generators,
        diagnose=_omega_diagnose, slicer=_omega_slicer, budget_provider=None)
    brain = _ob.OmegaBrain(adapters, budget=budget, memory_path=memory_path,
                           seed=seed)
    report = brain.run(str(source_ir), width)
    check = tcb_guard.verify_report(report)
    report["tcb_guard"] = check
    if report.get("status") in _ob.SUCCESS_STATUSES and not check["ok"]:
        report["status"] = "NOT_PROVED"
        report["outcome"] = "not_proved"
        report["reason"] = "tcb_guard_rejected"
    ledger = _tcb_ledger()
    if ledger is not None:
        ledger.record_report(dict(check, audit_head=report.get("audit_head")))
    return report


def omega_exit_code(report):
    """0 uniquement si évidence validée ET tcb_guard OK ; sinon 1 ou 2."""
    if report.get("outcome") == "verified" and \
            (report.get("tcb_guard") or {}).get("ok"):
        return 0
    return 1 if report.get("outcome") == "not_proved" else 2
