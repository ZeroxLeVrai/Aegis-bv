# Aegis-bv — architecture

| Module | Rôle |
|---|---|
| `ir.py` | IR BitVec 8/16/32/64/128 + SIMD 4×32, known/demanded-bits, coûts |
| `engine.rs`/`engine.py` | Moteur Rust -O3+LTO : pool+Barrier, 16-lanes L1, coupes exactes, seen lock-free, garde demanded |
| `smt_synth.py` | Bitwuzla QF_BV multi-largeur, free_consts ordonnés, CEGIS tiède |
| `egraph.py` | E-graph + identités Hyperion sonores + règles apprises (AEGIS_RULES) |
| `cache.py` | Cache content-addressed thread-safe (AEGIS_CACHE), rejeu Lean |
| `lean_judge.py` | Juge Lean bv_decide + audit axiomes, multi-largeur |
| `frontend.py` | Frontends stricts + scanner multi-blocs |
| `cli.py` | CLI (auto-PATH, --width/--free-consts/--demanded/--scan-file) |
| `source_tools.py` | Sources C/Rust pures, patchs, CEX, audit et hot-only |
| `solver_portfolio.py` | Portfolio SAT borné avec validation des modèles |
| `ai_propose.py` / `watch.py` | Adaptateurs locaux opt-in pour modèles et fichiers |
| `wasm_simd.py` / `mba.py` / `impact.py` | SIMD128, MBA et exports d'impact fail-soft |
| `ci_smoke.py` | Gate CI from scratch + preuve en lot |

Statuts moteur : FOUND / EXHAUSTED_NO_CANDIDATE / EXHAUSTED_WITH_HEURISTIC_DEDUP /
BUDGET_EXHAUSTED / TIMEOUT / INVALID_SPEC / RESOURCE_LIMIT / ERROR.
L'équivalence est prouvée par Lean ; la MINIMALITÉ n'est pas établie en général.

Allowlist Lean : propext, Classical.choice, Quot.sound, Lean.ofReduceBool,
Lean.trustCompiler.
