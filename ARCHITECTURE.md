# ARCHITECTURE — Aegis-bv 0.4.6 (1 page)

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
- `cli.py` / `menu.py` / `i18n.py` + `locales/{en,fr}` : interface bilingue.
- `diagnose.py` : diagnostic d'échec actionnable (n'affaiblit jamais).
- `cargo_aegis.py` (`cargo-aegis`), `action.yml`, `app.py`
  (`aegis-playground`) : écosystème 1-clic.
- `cache.py` : cache de preuves rejouées Lean (accélérateur, jamais juge).
- `branchless.py` (0.4.6) : templates branchless prouvés (abs/umin/umax/
  cmask 64 bits, formes XOR-masque) — générateur de candidats, jamais juge.
- `egraph.extract_dag_exact_multi` (0.4.6) : extraction multi-racines avec
  déduplication globale des e-classes partagées (coût d'union exact).

## Largeurs
Scalaire 8/16/32/64 (mulhu ≤ 64) ; SIMD 128/256/512 via garde `logic`
(diff_check puis preuve Lean directe). 128 bits : e-graph + SMT.
