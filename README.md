# Aegis-bv

English | [Français](README.fr.md)

[![CI](https://github.com/ZeroxLeVrai/Aegis-bv/actions/workflows/ci.yml/badge.svg)](https://github.com/ZeroxLeVrai/Aegis-bv/actions/workflows/ci.yml)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](LICENSE)
[![Lean 4.28.0](https://img.shields.io/badge/Lean-4.28.0-blue.svg)](https://lean-lang.org)

Aegis-bv is a superoptimizer for bitvector programs, in the spirit of
[Souper](https://github.com/google/souper),
[Minotaur](https://github.com/minotaur-toolkit/minotaur) and
[Alive2](https://github.com/AliveToolkit/alive2). Given a specification, it
discovers a cheaper equivalent program from scratch and certifies the
equivalence with Lean 4 `bv_decide`, followed by a `#print axioms` audit on a
strict whitelist. No Mathlib, no `sorry`.

Widths: 8, 16, 32, 64 and 128 bits.

## What is proved — and what is not

1. **Candidate found** — bounded search. *Nothing is proved at this stage.*
2. **Equivalence proved** — Bitwuzla (UNSAT) then Lean 4 `bv_decide`, for
   ALL inputs of the chosen width. `--demanded` never weakens the proof
   (sound known-bits guard on both sides).
3. **Minimality** — NOT established in general (budgets/timeouts).
   `--prove-optimal` reports optimality **scoped to the explored space**
   (`PROVED_OPTIMAL_IN_SPACE`), never an absolute claim.

Cost model: `Mul=5`, everything else `1` — an ABSTRACT model, not CPU cycles.

## Pipeline

- **E-graph** (egg-style): sound Hacker's Delight identities, learned rules,
  known-bits analysis; extraction with DAG-cost sharing.
- **Rust engine** (`-O3 + LTO fat + panic=abort`): 16-lane L1 evaluation
  first, dead-register cuts, canonical ordering, sound neutral/absorbing
  rewrites, extended cancels, lock-free shared dedup table, multi-width
  word engines (8/16/32/128), native const-mul chains.
- **SMT**: Bitwuzla QF_BV symbolic equivalence, strict free-magic-constant
  ordering, watchdog with persistent worker.
- **Lean 4 judge**: `bv_decide` theorems, batch proving with bisectional
  portable fallback, conditional theorems (`nsw`/`nuw`/`exact`, "diamonds")
  under `--ll-flags`.

## Install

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

## One-command try (Colab)

```python
!curl -fsSL -o /tmp/boot.py https://raw.githubusercontent.com/ZeroxLeVrai/Aegis-bv/main/boot.py && python /tmp/boot.py
```

## Oracles

1. Differential testing (base + random + counterexamples).
2. Bitwuzla QF_BV symbolic equivalence — UNSAT = proof.
3. Lean 4 `bv_decide` — theorem + `#print axioms` audit.

CLI return codes: `0` artifact written and re-verified; `2` failure (does NOT
prove optimality); `3` cost mismatch; `4` Lean re-verification failed.

See [`aegis_bv/README.md`](aegis_bv/README.md) for the full architecture.
