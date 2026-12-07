# V12.3 ULTIME — Superoptimiseur BitVec 64 certifié (Lean 4 `bv_decide`)

Pipeline CEGIS à 5 étages + 3 oracles qui **synthétise, prouve et certifie** des
programmes BitVec-64 optimaux pour 9 benchmarks niveau LLVM / Cranelift / Hacker's
Delight. Aucun candidat n'est cru sur parole : le juge final est
**Lean 4 v4.28.0 `bv_decide` natif** + audit `#print axioms` en liste blanche
(propext, Classical.choice, Quot.sound, Lean.ofReduceBool, Lean.trustCompiler).
Zéro Mathlib, zéro `sorry`.

## Architecture

| Étage | Rôle |
|---|---|
| E-graph | saturation de règles sonores sur Z/2⁶⁴ (egg/Denali/OptiSat/blaze), extraction min-coût |
| Rust `-O3` | DFS multi-cœurs work-stealing, known-bits (style souper), coût ≤ 4 (`rust1`) puis ≤ 8 (`rustdeep`) |
| Bitwuzla QF_BV | synthèse profonde pilotée SMT (coût ≤ 6) |
| Hints | base de patterns IR (Hacker's Delight + **motifs découverts par le moteur puis certifiés CI**) |
| Oracles | (1) test différentiel 256 aléatoires + CEX, (2) équivalence symbolique Bitwuzla, (3) Lean `bv_decide` + `#print axioms` |

Synchronisation stricte Rust / Python / Bitwuzla / Lean : mêmes opérateurs, même
ordre, constantes passées au moteur par CLI (source unique).

## Résultats certifiés (CI, run 47797921846)

| Benchmark | Coût initial | Coût optimal | Gain | Preuve |
|---|---|---|---|---|
| `opt_isolate_lsb` | 3 | 2 | -33% | ✓ Lean |
| `opt_branchless_abs` | 3 | 3 | — | ✓ Lean |
| `opt_mul_const_45` | 5 | 4 | -20% | ✓ Lean |
| `opt_parity_low4` | 10 | **5** | -50% | ✓ Lean |
| `opt_popcount_byte_8` | 11 | 11 | — | ✓ Lean |
| `opt_rotate_xor_hash` | 3 | 3 | — | ✓ Lean |
| `opt_branchless_min_u64` | 5 | 2 | -60% | ✓ Lean |
| `opt_branchless_max_s64` | 5 | 2 | -60% | ✓ Lean |
| `opt_avg_floor_u64` | 4 | 4 | — | ✓ Lean |

Découvertes notables du moteur (certifiées par les 3 oracles) :
- Parité coût 5 : `(1 & ((3 - (x ^ (x << 2))) >>> 3))`
- mul45 coût 4 : `((x + (x <<< 2)) + ((x + (x <<< 2)) <<< 3))`

## Performance de la boucle d'optimisation (JOURNAL.md)

| État | Mur du pipeline complet (CI) | Somme séquentielle |
|---|---|---|
| Baseline | 1246.3 s | 2964.7 s |
| Fin de boucle (itération 10) | **26 s** (47.9×) | **7.4 s** (401×) |

9/9 théorèmes PROVED et **coûts certifiés strictement identiques** à chaque itération
adoptée — la porte anti-régression est tenue par les 3 oracles ré-exécutés à chaque run.
Historique complet hypothèse → mesure → verdict (ADOPTÉ/REJETÉ) : [JOURNAL.md](JOURNAL.md).

## Utilisation

```bash
python3 v12_ultime.py            # pipeline complet → V12_Certified.lean + v12_results.json + README_V12.md
python3 ci_smoke.py              # test rapide (sous-ensemble)
```

Livrables : `V12_Certified.lean` (suite complète revérifiée en une passe),
`v12_results.json` (détail par benchmark), `README_V12.md` (généré).

Variables utiles : `V12_SKIP_STAGES` (sauts d'étages mesurés), `V12_NODE_BUDGET_STAGE1`,
`V12_ENGINE_TESTS` (pré-semis), `V12_RUSTDEEP_SKIP_S`, `V12_STAGE2_BUDGET`.

## CI

`.github/workflows/ci.yml` : job `smoke` à chaque push ; job `full` (pipeline complet +
artefact `V12-livrables`) sur commit contenant `[full]`.
