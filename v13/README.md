# V13 — Outil généraliste de recherche (superoptimiseur certifié Lean 4)

Refonte modulaire de `v12_ultime.py` : plus aucun raccourci codé en dur par nom
de benchmark. Le pipeline découvre des optimisations **from scratch** sur des
fonctions inédites et les certifie en Lean 4 v4.28.0 (`bv_decide` natif,
zéro Mathlib, zéro `sorry`, audit `#print axioms` en liste blanche).

## Architecture

| Module | Rôle |
|---|---|
| `ir.py` | IR commun BitVec 64 (`parse_spec_ir`, `ir_eval`, `prog_to_lean`, coûts) |
| `engine.rs` / `engine.py` | Moteur Rust `-O3` work-stealing, 100 % agnostique : la spec IR et le pool de constantes sont passés par CLI (`--spec-ir`, `--const`) |
| `smt_synth.py` | Synthèse SMT Bitwuzla QF_BV (encodage opérateurs/sélections de registres en variables symboliques) |
| `egraph.py` | E-graph Union-Find + hashconsing d'e-classes (style `egg`/`egglog`), saturation + extraction min-coût |
| `cache.py` | Cache persistant content-addressed (`verified_cache.json`, clé SHA-256 de l'expression canonique) |
| `lean_judge.py` | Juge final Lean 4 : `bv_decide` + audit d'axiomes, suite `Optimized.lean` |
| `frontend.py` | Frontends sous-ensembles stricts : expressions C-like, WAT (une fonction, expression folded i64), LLVM IR (un basic block SSA linéaire i64, sans `nuw`/`nsw`, shifts constants 0-63) — tout le reste est rejeté explicitement |
| `cli.py` | Point d'entrée unique (voir ci-dessous) |
| `ci_smoke.py` | Gate CI : découverte from scratch (cache neuf) + preuve Lean sur cibles inédites |

## Usage

```bash
python3 cli.py --expr "(x ^ (x & (x - 1)))" --arity 1
python3 cli.py --spec "mul:0,4" --consts 0,1,3,73 --name v13_mul73
python3 cli.py --wat kernel.wat --out Optimized.lean
python3 cli.py --ll kernel.ll  --out Optimized.lean
```

Sorties : candidat optimisé, coût IR (Mul=5, reste=1 — modèle ABSTRAIT de
recherche, pas des cycles CPU), étage vainqueur (egraph / rust / bitwuzla /
cache), suite Lean certifiée `Optimized.lean`. Statuts moteur séparés :
FOUND / EXHAUSTED_NO_CANDIDATE / EXHAUSTED_WITH_HEURISTIC_DEDUP /
BUDGET_EXHAUSTED / TIMEOUT / INVALID_SPEC / RESOURCE_LIMIT / ERROR.
Codes retour CLI : 0 (artefact écrit + revérifié), 2 (échec — aucun fichier
Lean écrit), 3 (coût incohérent), 4 (re-vérification Lean échouée).
L'équivalence est prouvée par Lean ; la MINIMALITÉ n'est pas établie en
général (recherche bornée par coûts max, budgets de nœuds et timeouts).

## CI

`.github/workflows/ci.yml` : job `v13-smoke` — compile le moteur Rust,
exécute `python -m py_compile v13/*.py menu_v13.py colab_v13.py tests/*.py`,
`python -m unittest discover -s tests -v`, puis `v13/ci_smoke.py`
(5 cibles inédites : `x*73`, `isolate_lsb`, `rot_hash`, `abs`, `x*45`),
exige PROVED + coût strictement inférieur à la spec + suite Lean `OK`.
Bitwuzla est épinglé (`bitwuzla==0.11.1`). Le smoke cinq cibles n'est PAS
une preuve de généralité : c'est un garde-fou de non-régression.

L'allowlist Lean (`#print axioms`) accepte : propext, Classical.choice,
Quot.sound, Lean.ofReduceBool et Lean.trustCompiler (nécessaire pour
Lean 4.28.0 avec `bv_decide`). Tests de régression dans `tests/`
(frontends, e-graph, protocole moteur, scanner, CLI, cache, Colab, menu).

## Références

- `google/souper` — Known-Bits / superoptimisation LLVM
- `egraphs-good/egg`, `egglog` — e-graphs Union-Find, extraction
- `bitwuzla/bitwuzla` — solveur QF_BV champion SMT-COMP
- `AliveToolkit/alive2` — sémantique LLVM, boucle CEGIS
- `bytecodealliance/wasmtime` (Cranelift `isle`) — réduction de force
- `leanprover/lean4` (`Std.Tactic.BVDecide`) — vérification par bit-blasting
