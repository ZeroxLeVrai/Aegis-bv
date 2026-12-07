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
| `frontend.py` | Frontends universels : expressions C-like, WebAssembly Text (`.wat`), LLVM IR (`.ll`) |
| `cli.py` | Point d'entrée unique (voir ci-dessous) |
| `ci_smoke.py` | Gate CI : découverte from scratch (cache neuf) + preuve Lean sur cibles inédites |

## Usage

```bash
python3 cli.py --expr "(x ^ (x & (x - 1)))" --arity 1
python3 cli.py --spec "mul:0,4" --consts 0,1,3,73 --name v13_mul73
python3 cli.py --wat kernel.wat --out Optimized.lean
python3 cli.py --ll kernel.ll  --out Optimized.lean
```

Sorties : candidat optimisé, coût IR (Mul=5, reste=1), étage vainqueur
(egraph / rust / bitwuzla / cache), suite Lean certifiée `Optimized.lean`.

## CI

`.github/workflows/ci.yml` : job `v13-smoke` — compile le moteur Rust,
lance `v13/ci_smoke.py` (5 cibles inédites : `x*73`, `isolate_lsb`,
`rot_hash`, `abs`, `x*45`), exige PROVED + coût strictement inférieur à la
spec + suite Lean `OK`. Le job `full` relance le pipeline V12 complet sur
demande (`[full]` dans le message de commit ou `workflow_dispatch`).

## Références

- `google/souper` — Known-Bits / superoptimisation LLVM
- `egraphs-good/egg`, `egglog` — e-graphs Union-Find, extraction
- `bitwuzla/bitwuzla` — solveur QF_BV champion SMT-COMP
- `AliveToolkit/alive2` — sémantique LLVM, boucle CEGIS
- `bytecodealliance/wasmtime` (Cranelift `isle`) — réduction de force
- `leanprover/lean4` (`Std.Tactic.BVDecide`) — vérification par bit-blasting
