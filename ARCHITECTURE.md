# ARCHITECTURE — Aegis-bv 0.6.3 (1 page)

## Flux de données
`frontend.py` (LLVM `.ll` / WAT / C-expr / spec IR → IR SSA 5-tuples) →
`pipeline.optimize` → étages générateurs → oracles → artefacts
(`.lean` certifié, C99/Rust/AVX émis, JSON).

## Invariants fail-closed (non négociables)
1. **Jamais de statut sans preuve** : tout candidat passe `diff_check`
   (exécution différentielle), Bitwuzla, Lean 4 `bv_decide` +
   `#print axioms` (aucun axiome caché). Un étage qui ne peut pas prouver
   ne propose rien.
2. **Les étages ne sont que des GÉNÉRATEURS** (e-graph, constmul,
   constdiv, lean_db, Rust, SMT) : jamais un juge.
3. **Fail-soft/fail-closed** : outil absent (lean, bitwuzla, llvm-mca,
   cargo) → statut honnête, jamais inventé ; aucune écriture sans preuve.

## Étages (dans `aegis_bv/pipeline.py`)
- **e-graph** (`egraph.py`) : saturation par règles apprises + extraction
  DAG-aware bornée (`extract_dag_exact`, B&B). Les références répétées à une
  même classe enfant sont dédupliquées ; des descendants partagés entre
  classes distinctes peuvent encore être surcomptés. Budget épuisé : repli
  glouton ; aucune minimalité globale n'est revendiquée.
- **constmul** (`const_mul.py`) : `x*C` → chaînes add/sub/shl
  (Hacker's Delight 10-2, cache persistant, BFS Rust natif).
- **constdiv** (`const_div.py`) : `x/d`, `x%d` → magic Granlund-Montgomery
  (condition exacte O(1), schémas simple + increment, pow2 8..128).
- **lean_db** (`lean_library.py`, opt-in `--lean-db`) : mine d'or
  d'identités BitVec ; ne propose que des candidats re-vérifiés.
- **rust** (`engine.rs` via `engine.py`) : recherche native (mulhu non
  supporté côté Rust → INVALID_SPEC fail-soft).
- **bitwuzla** (`smt_synth.py`) : synthèse SMT avec watchdog propre
  (`SmtWatchdog._kill` ferme stdin).

## Modules
- `ir.py` : sémantique de référence unique (`ir_eval`), coûts, émission
  Lean (`prog_to_lean`, let-bindings sur DAG partagé).
- `lean_judge.py` : `build_suite` (+ `boost`), `run_lean`, verdicts.
- `ll_ast.py` (0.4.5) : parseur AST LLVM récursif descendant en Python pur
  (spans absolus) — complète `scan_ll_blocks` pour la découpe des DAGs
  purs d'`opt-aegis` (priorité scanner, complément AST, `parse_ll` juge).
- `mem_sym.py` (0.4.5) : mémoire symbolique + certificats Lean
  (forwarding, déterminisme, non-aliasing) — réécriture fail-closed.
- `lean_server.py` (0.4.5) : serveur Lean 4 persistant (LSP stdio),
  repli subprocess transparent, `AEGIS_LEAN_SERVER=0` pour désactiver.
- `mem_vec.py` : vectorisation SLP mémoire, nommage SSA unique (`%mv{i}va/vb`).
- `resources.py` : profils eco/balanced/max/extreme (RAM/CPU/budgets).
- `emitcode.py` : émission C99/Rust (refus sans PROVED).
- `mca_cost.py` : coût matériel llvm-mca (+ `--bench-vs-llvm` avant/après).
- `cli.py` / `menu.py` / `i18n.py` + `aegis_bv/locales/{en,fr}` : interface bilingue.
- `diagnose.py` : diagnostic d'échec actionnable (n'affaiblit jamais).
- `cargo_aegis.py` (`cargo-aegis`), `action.yml`, `app.py`
  (`aegis-playground`) : écosystème 1-clic.
- `cache.py` : cache de preuves rejouées Lean (accélérateur, jamais juge).
- `branchless.py` (0.4.6) : templates branchless prouvés (abs/umin/umax/
  cmask 64 bits, formes XOR-masque) — générateur de candidats, jamais juge ;
  0.4.7 : `force_branchless` (élimination complète des select, suffixe
  généralisé) au service de `--certify-ct`.
- `egraph.extract_dag_exact_multi` (0.4.6) : extraction multi-racines avec
  déduplication globale des e-classes partagées (coût d'union exact).
- `constant_time.py` (0.4.7) : synthèse Constant-Time certifiée — modèle de
  fuite {udiv, urem, select}, certificat Lean à deux théorèmes (équivalence
  `bv_decide` + absence structurelle de fuite `rfl`) ; CLI `--certify-ct` /
  `--secret-inputs` (PROVED refusé sans certificat CT effectif).
- `pcc_bundle.py` (0.4.7) : Proof-Carrying Code — `--emit-pcc` (code C99/
  Rust, IR canonique, théorème Lean, SHA-256 lié) et `--verify-pcc`
  (intégrité cryptographique + rejeu du juge Lean, fail-closed).
- `lean_judge` polymorphe (0.4.7) : ∀ (w : Nat) bit-à-bit (`simp` ordonné :
  commutativité, associativité, De Morgan) et arithmétique (`toNat` +
  `omega`), garde `(hw : w ≥ 1)` ; promotion automatique
  `PARAMETRIC_LEAN_OK` dans le pipeline (repli silencieux à largeur fixe).

## Modules 0.4.8 — contrôle de flux, SIMD 8/16, non-linéaire, benchmark
- `ll_ast.py` (étendu) : `lift_diamonds` (losanges `br`+`phi` multi-
  instructions → `select`, branches pures fusionnées), `unroll_small_loops`
  (boucles pures à compteur constant N ≤ 8, mono-bloc ou latch séparé,
  accumulateurs chaînés `%v.u{k}` — fail-soft : borne non littérale ou
  prédécesseurs multiples → boucle intacte), `lower_llvm_intrinsics`
  (llvm.fshl/fshr→rotations, bswap/bitreverse→shifts+masques,
  {u,s}{min,max}→icmp+select ; SEUL i64, fail-closed), `cfg_segments` +
  `count_cfg_opportunities`.
- `ir.py` / `emit_simd.py` : ops vectorielles 8/16 bits (vadd8/16, vsub8/16,
  vsaddsat8/16, vssubsat8/16) sur 128/256/512 — évaluation par voie exacte,
  encodage Lean par tranches, intrinsèques C/Rust AVX2/AVX-512 + NEON
  (vqaddq/vqsubq).
- `nonlin_synth.py` : identités modulaires composées hors de portée SMT —
  reconstruction div/mod (`x = d·(x/d) + (x%d)`, coût 1 au lieu de 46),
  réassociation `mul(mul(x,a),b) → mul(x, a·b)`, chaînes add/sub constantes ;
  juge Lean 4 arithmétique exact (`toNat` + `omega`) — l'inverse modulaire
  `udiv exact` est JAMAIS émis (faux en enveloppé, w=3 d=3 x=3).
- `frontend.py` : abaissement des intrinsèques i64 avant le garde
  `_LL_FORBIDDEN` ; DCE à ré-étiquetage compact des registres (les blocs à
  code mort ne tombent plus dans `validate_regs`).
- `opt_aegis.py` : pré-passe `_intrinsic_prepass` (fail-soft), fusion des
  blocs CFG (priorité aux zones losange/boucle sur les fragments scanner),
  rapport `diamonds`/`unrolled`/`intrinsics`.
- `benchmarks/report_md.py` : rapport comparatif `clang -O3` vs Aegis
  (cycles llvm-mca, coût IR, latence, temps de preuve, verdicts) —
  `python3 benchmarks/run.py --report benchmarks/report.md`.

## Modules 0.4.9 — constdiv Lean, casts, noalias, CEGIS
- `const_div.py` : preuves Lean 4 urem/increment restructurées (pont
  `Nat.div_add_mod` + `omega`, formes validées CI pour les `udiv`
  simples) — les `urem`/`increment` restent refusés fail-closed par le
  kernel Lean (terme trop profond), candidats validés exhaustivement
  côté `verify_rewrites_exact`.
- `resources.py` : timeout SMT Bitwuzla `balanced` 300 s → 15 s (les
  profils `max`/`extreme` gardent leurs budgets longs) ; court-circuit
  de la course Rust ∥ Bitwuzla quand un étage spécialisé (constmul OU
  constdiv) a déjà un candidat à réduction stricte de coût.
- `ir.py` / `egraph.py` / `engine.rs` : conversions de largeur natives
  `zext` / `sext` / `trunc` (k = largeur source via registre constant) —
  évaluation exacte, absorption e-graph (composition `f(f(x,k2),k1)`,
  traversée de masque `and(zext(x,k),C)`), encodage Lean
  `zeroExtend`/`signExtend`/`extractLsb'`, évaluation Rust miroir
  (hors espace de recherche : l'IR de la spec reste intact).
- `ll_ast.py` / `mem_sym.py` : attribut `noalias` des paramètres parsé
  (`Func.noalias_params`, émis par rustc pour les `&mut`) — un store via
  une base `noalias` n'invalide ni le forwarding ni les stores des autres
  bases `noalias` (Store-to-Load Forwarding entre tableaux séparés) ;
  toute base inconnue ou partagée reste conservative.
- `pipeline.py` : boucle CEGIS rapide — tout contre-exemple qui réfute un
  candidat est injecté immédiatement dans le jeu de tests L1 du moteur
  Rust (`--cex`, en tête des 16 lanes) ; oracle uniquement, preuves
  inchangées.

## Modules 0.5.0 — parallélisme, LUT, uarch réel, KB/DB, --compile-c
- `benchmarks/suite.py` : `clang_metrics` n'émet plus `-emit-llvm` —
  `llvm-mca` analyse du vrai assembleur natif (colonnes cycles/gains
  complètes).
- `smt_synth.py` : encodage Bitwuzla des opcodes SIMD (`vadd32`,
  `vextract32`, `vperm32`, saturation signée, SWAR générique 8/16/32) via
  découpage `bv_extract`/`bv_concat` ; dispatcher fail-soft — un opcode
  non encodable écarte le terme du pool SMT au lieu de lever `KeyError`.
- `lean_judge.py` : les `have` arithmétiques du chemin constdiv sont
  externalisés en `theorem …_aux` (`_fact_aux_thms`) — plus
  d'auto-référence du théorème principal, les 8 divisions passent le
  contrôle TCB.
- `benchmarks/run.py` : `resolve_resource_plan()` câblé (`--profile`,
  `AEGIS_PROFILE`) — timeout SMT du profil respecté (15 s en `balanced`).
- `engine.rs` : recherche énumérative parallélisée (`std::thread::scope`,
  `std` pur) — branches initiales réparties sur `threads` cœurs, collecte
  canonique DÉTERMINISTE (tri coût/instr/clé programme), contre-exemples
  CEGIS propagés à tous les workers.
- `ll_ast.py` + `mem_sym.py` : pliage des tables de constantes
  (`fold_constant_luts`, `lut_fold_pass`) — load dans une globale
  `constant [N x iT]` avec index prouvé in-bonds → arbre `icmp+select`
  bit-à-bit ; fail-closed (volatile/atomic/index non borné = refus).
- `pipeline.py` : sélection finale par cycles réels — tous les candidats
  prouvés (jusqu'à `AEGIS_UARCH_MAX_PROOFS`) sont classés par
  `uarch_twin.refine_with_mca` (`Block RThroughput`, cycles totaux,
  départage analytique, fail-soft) ; `AEGIS_UARCH=0` restaure « premier
  prouvé gagne ».
- `kb_ext.rs` + `egraph.py` : KnownBits bidirectionnel + DemandedBits
  (`db_value`/`db_prog`/`db_prune`) — élagage des instructions mortes et
  renumérotation SSA avant émission ; fusions de masques e-graph
  (`_db_folds`).
- `cli.py` (`--compile-c`) + `pcc_bundle.py` (enveloppe multi-packs
  `aegis-pcc-multi`) : mode compilateur drop-in — clang -O1 -S
  -emit-llvm, îlots purs optimisés puis certifiés un à un (îlot non
  prouvé = inchangé), émission C + pack PCC scellé SHA-256.

## Modules 0.6.3 — workflows communauté
- `source_tools.py` : parsing strict des fonctions C/Rust pures, patchs Git,
  suggestions d’hypothèses CEX, audit de réécriture et filtrage hot ; les formes
  ambiguës sont refusées plutôt que traduites approximativement.
- `solver_portfolio.py` : encodage CNF borné des opérations scalaires et course
  externe Kissat/CaDiCaL ; toute indisponibilité retombe sur Bitwuzla.
- `ai_propose.py` / `watch.py` / `official_db.py` : adaptateurs opt-in pour un
  modèle local, un watcher de fichiers et un pack Lean officiel validé ; aucun
  asset absent n’est simulé.
- `wasm_simd.py` / `mba.py` / `impact.py` : frontend SIMD128 certifié limité,
  réécriture MBA vérifiée et exports énergie/tests aux limites fail-closed.

## Largeurs
Scalaire 8/16/32/64 (mulhu ≤ 64) ; SIMD 128/256/512 via garde `logic`
(diff_check puis preuve Lean directe). 128 bits : e-graph + SMT.
