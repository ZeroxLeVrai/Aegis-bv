# Aegis-bv

English | [Français](README.fr.md)

[![CI](https://github.com/ZeroxLeVrai/Aegis-bv/actions/workflows/ci.yml/badge.svg)](https://github.com/ZeroxLeVrai/Aegis-bv/actions/workflows/ci.yml)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](LICENSE)
[![Lean 4.28.0](https://img.shields.io/badge/Lean-4.28.0-blue.svg)](https://lean-lang.org)

Aegis-bv is a multi-width bitvector superoptimizer (8/16/32/64/128 bits) in
the spirit of [Souper](https://github.com/google/souper),
[Minotaur](https://github.com/minotaur-toolkit/minotaur) and
[Alive2](https://github.com/AliveToolkit/alive2). Given a specification, it
discovers a cheaper equivalent program from scratch (CEGIS) and certifies the
equivalence with Lean 4 `bv_decide`, followed by a `#print axioms` audit on a
strict whitelist. No Mathlib, no `sorry`.

## Architecture

- **Frontend**: CLI expressions, LLVM IR (`--ll`), WAT (`--wat`); supported
  widths 8, 16, 32, 64 and 128 bits.
- **E-graph** (egg-style): sound Hacker's Delight identities, learned rules,
  known-bits analysis; extraction with DAG-cost sharing (each child e-class
  counted once).
- **Rust engine** (`-O3 + LTO fat + panic=abort`, no Cargo): 16-lane L1
  evaluation first, dead-register cuts, canonical ordering, sound
  neutral/absorbing rewrites, extended cancels, lock-free shared dedup
  table, multi-width word engines (8/16/32/128), native const-mul chains.
- **SMT**: Bitwuzla QF_BV symbolic equivalence, strict free-magic-constant
  ordering, watchdog with persistent worker, optional location encoding
  (`AEGIS_SMT_LOC=1`).
- **Discovery stages**: e-graph candidates, Rust enumeration ∥ Bitwuzla
  CEGIS (race, disable with `--no-race`), const-mul chains, `lut3` and
  SWAR→SIMD proposals.
- **Lean 4 judge**: `bv_decide` theorems, batch proving with bisectional
  portable fallback, conditional theorems (`nsw`/`nuw`/`exact`, "diamonds")
  under `--ll-flags`.
- **Failure diagnosician** (`diagnose.py`): every `FAILED` run reports an
  actionable machine code (`TRIVIAL_COST`, `PROVED_UNSAT_IN_SPACE`,
  `MISSING_MAGIC_CONST`, `BUDGET_OR_TIMEOUT` or none) plus a suggested CLI
  fix — it never changes the status and never claims optimality.
- **Exports**: fail-closed C99 / Rust / SIMD (`vadd32`-style) emit, refused
  unless the result is fully proved.

## Comparison

Feature comparison only; benchmarks with identical inputs/budgets are a
separate protocol, and no superiority claim is made here.

| Aspect            | Aegis-bv                         | Minotaur                          | Souper                    |
|-------------------|----------------------------------|-----------------------------------|---------------------------|
| Domain            | BitVec (exprs / LLVM IR / WAT)   | LLVM IR                           | LLVM IR (instcombine)     |
| Widths            | 8/16/32/64/128                   | via LLVM types                    | iN words                  |
| Search            | E-graph + Rust ∥ SMT CEGIS       | E-graph + enumerative             | SMT-based enumeration     |
| Solver            | Bitwuzla (QF_BV)                 | Z3                                | SMT (Z3)                  |
| Final certificate | Lean 4 `bv_decide` + axioms audit | Alive2 fixpoint checks           | none (per-inst checks)    |
| SIMD-specific ops | `vadd32`, `lut3`, SWAR proposals | —                                 | —                         |
| Conditional flags | `nsw`/`nuw`/`exact` hypotheses   | via Alive2                        | nsw/nuw                   |
| Interface         | CLI + interactive menu (EN/FR)   | pass + toolkit                    | pass + tool               |

## Key Advantages

- **End-to-end certificate**: a candidate is only reported after Lean 4
  `bv_decide` proves equivalence for ALL inputs of the width, with an
  explicit `#print axioms` whitelist audit (no Mathlib, no `sorry`).
- **Honest statuses**: `PROVED`, `CANDIDATE`, `FAILED`,
  `PROVED_OPTIMAL_IN_SPACE`, … — minimality is never claimed in general;
  `--prove-optimal` scopes optimality to the explored space only.
- **Multi-width by construction**: the same pipeline runs on 8-bit through
  128-bit words, including SIMD-width 128 operations.
- **Actionable failures**: every `FAILED` run comes with a diagnosis code
  and a concrete next command instead of a bare error.
- **Bilingual UI**: English/French selection at boot (`--lang`, menu option
  `L`, on-demand download of a single `locales/<lang>/strings.json`); machine
  statuses, JSON keys and Lean code are never translated.

## Roadmap

- v23.0.0 (current): certified in-place IR rewriting (`--rewrite-ir`),
  persistent `const_mul` chain cache, fast 128-bit `logic` proof path
  (differential check then Lean `bv_decide` directly), Rust multi-width
  engine fast prune and fixed lut3 constant-leaf handling.
- v22.2.0: benchmark-driven critical fixes (`lut3` multi-statement
  trees, SMT location encoding at `m=2`), `--fast` by default in the UI,
  actionable failure diagnosician, polished bilingual language box.
- Next: comparative benchmark protocol with identical inputs/budgets vs
  Souper/Minotaur, adaptive CEGIS with counterexample bank growth, LRAT
  certificate checker integration, SIMD lifting coverage.

## Installation

```bash
pip install -e .            # aegis_bv package + entry points
aegis-bv --expr "(x * 73)" --consts 0,1,3,73 --max-cost 4
aegis-menu
```

Language: `aegis-bv --lang en` (or `--lang fr`); the interactive menu asks
once (`1` English / `2` Français), stores the choice in `~/.aegis_lang`, and
only downloads the selected `locales/<lang>/strings.json` file on demand.
Machine statuses (`PROVED`, `CACHED`, `CANDIDATE`, `FAILED`,
`BUDGET_EXHAUSTED`, …), JSON keys and emitted Lean code are never translated.

## Usage

```bash
aegis-bv --expr "(x ^ y) & 1" --consts 0,1
aegis-bv --spec spec.txt --width 32 --max-cost 5
aegis-bv --ll input.ll --ll-flags
aegis-bv --expr "(x * 5) & 0xF" --consts 0,1 --free-consts 1 --width 64
aegis-bv --expr "(x + x) & 0xFF" --width 128 --prove-optimal
aegis-bv --scan-file input.ll --rewrite-ir input.opt.ll
```

**Fast mode is the default**: the CLI runs `--fast` unless `--exhaustive` is
given. Fast mode stops Rust/SMT as soon as a strict gain is found at stage 0
(the proof chain is unchanged — the gain is still fully re-proved). Pass
`--exhaustive` to force the complete search (Rust ∥ Bitwuzla even after a
stage-0 gain). `--fast` is still accepted for backward compatibility and is
mutually exclusive with `--exhaustive`.

Useful flags: `--consts` (constant pool), `--free-consts K` (allow K SMT
free constants — helps magic-number specs), `--sketch` (lock the e-graph
candidate as SMT sketch), `--demanded` (known-bits demand, never weakens
the proof), `--emit-c/--emit-rust/--emit-simd-c/--emit-simd-rust`
(fail-closed exports), `--json` (machine-readable output, includes the
`diagnosis` dict on failure), `--lang {en,fr}`.

**Certified in-place IR rewriting (`--rewrite-ir PATH`, with `--scan-file`)**:
after a scan succeeds and every proved block is certified `OK` by Lean 4
(`bv_decide`), the `.ll` file is rewritten with the optimized SSA
instructions — LLVM register names and everything else preserved. Fail-closed:
any block that is not proved (or whose reassembly cannot be rendered with
certainty) stays strictly unchanged, and the output is written atomically.

**Persistent `const_mul` cache**: constant-multiply chains (replacing
`x * C` with shift/add/sub sequences) are memoized in
`const_mul_cache.json` inside the Aegis cache directory (respects
`AEGIS_CACHE`). Known constants (45, 73, 105, 315, ...) resolve in under
0.1 ms on subsequent runs instead of re-running the BFS. The cache is a
pure accelerator: every replayed chain is still fully re-verified by the
Bitwuzla + Lean 4 oracles.

## One-command try (Colab)

```python
!curl -fsSL -o /tmp/boot.py https://raw.githubusercontent.com/ZeroxLeVrai/Aegis-bv/main/boot.py && python /tmp/boot.py
```

## Exit Codes

| Code | Meaning                                                          |
|------|------------------------------------------------------------------|
| 0    | artifact written and re-verified                                 |
| 2    | failure — does NOT prove optimality; a `diagnosis` dict is reported |
| 3    | cost mismatch                                                    |
| 4    | Lean re-verification failed                                      |

## References

- [google/souper](https://github.com/google/souper) — superoptimizer for
  LLVM IR.
- [minotaur-toolkit/minotaur](https://github.com/minotaur-toolkit/minotaur) —
  e-graph based superoptimizer.
- [AliveToolkit/alive2](https://github.com/AliveToolkit/alive2) — automatic
  translation validation for LLVM.
- [bitwuzla/bitwuzla](https://github.com/bitwuzla/bitwuzla) — SMT solver for
  fixed-size bit-vectors.
- [egg-tng/egg](https://github.com/egg-tng/egg) — e-graphs / equality
  saturation.
- [lean-lang/lean4](https://github.com/lean-lang/lean4) — Lean 4 theorem
  prover (`bv_decide`).

See [`aegis_bv/README.md`](aegis_bv/README.md) for the full architecture.
