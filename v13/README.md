# V15 — Outil généraliste de recherche (superoptimiseur certifié Lean 4)

Refonte modulaire : aucun raccourci codé en dur par nom de benchmark. Le
pipeline découvre des optimisations **from scratch** et les certifie en
Lean 4 v4.28.0 (`bv_decide` natif, zéro Mathlib, zéro `sorry`, audit
`#print axioms` en liste blanche).

## Architecture

| Module | Rôle |
|---|---|
| `ir.py` | IR commun BitVec 8/16/32/64/128 + SIMD 4×32 (`ir_eval`, `prog_to_lean` byte-compatible V13 en 64, known-bits, demanded-bits, coûts) |
| `engine.rs` / `engine.py` | Moteur Rust `-O3` work-stealing 64 bits, agnostique (`--spec-ir`, `--const`), `--demanded` avec garde known-bits sonore, `max_cost > 250` → `INVALID_SPEC` |
| `smt_synth.py` | Synthèse Bitwuzla QF_BV multi-largeur, `free_consts` (constantes magiques symboliques), brisure de symétrie sonore (commutatif + garde code-mort), SIMD sans extracteurs indexés (SWAR + shifts constants) |
| `egraph.py` | E-graph Union-Find + hashconsing, saturation + extraction DP, base de règles apprises `learned_rules.json` (post-preuve Lean, `lean_sha`, env `V15_RULES`) |
| `cache.py` | Cache content-addressed multi-largeur (`verified_cache.json`), preuve liée à (prog, consts, width), rejeu Lean à chaque hit |
| `lean_judge.py` | Juge final Lean 4 : `bv_decide` + audit d'axiomes, `width` paramétré, suite en lot |
| `frontend.py` | Frontends stricts (C-like, WAT folded + icmp/select, LLVM SSA + icmp/select typé i1) + scanner multi-blocs (`scan_file`, mini-fonctions repassées dans les parseurs — validation intégrale réutilisée) |
| `cli.py` | Point d'entrée unique (`--width`, `--free-consts`, `--demanded`, `--scan-file`) |
| `ci_smoke.py` | Gate CI : découverte from scratch + preuve Lean sur cibles inédites |

## Usage

```bash
python3 cli.py --expr "(x ^ (x & (x - 1)))" --arity 1
python3 cli.py --spec "mul:0,4" --consts 0,1,3,73 --name mul73
python3 cli.py --expr "(x * 73)" --free-consts 1     # constantes magiques
python3 cli.py --expr "((x + 1) & 0xFF)" --demanded auto
python3 cli.py --expr "(x + 1)" --width 32
python3 cli.py --wat kernel.wat --out Optimized.lean
python3 cli.py --ll kernel.ll  --out Optimized.lean
python3 cli.py --scan-file programme.ll              # → Certified_Project.lean
