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

## Aegis-bv v25 — « Next-Gen Verified Superoptimizer » (25.0.0-alpha.1)

v25 turns Aegis-bv into a 1-click verified-superoptimizer ecosystem:
constant division/modulo by Granlund–Montgomery magic numbers (`udiv`/`urem`
cost 20 → 6–15, widths 8/16/32/64 + pow2 up to 128), exact DAG-cost e-graph
extraction (branch-and-bound), hardware before/after benchmarking
(`--bench-vs-llvm` via llvm-mca), a native Rust crate optimizer
(`cargo-aegis`), a reusable GitHub Action, and a real-time web playground —
everything fail-closed, everything Lean 4-certified.

**Footprint & capabilities** (feature comparison only — no superiority claim):

| Aspect        | Aegis-bv v25                     | Minotaur                | Souper              |
|---------------|----------------------------------|-------------------------|---------------------|
| Footprint     | pure Python stdlib (+ embedded Rust engine built on the fly) | full LLVM toolchain | LLVM + solver build |
| Install       | `pip install .`                  | LLVM pass + toolkit     | build from source   |
| Certificates  | Lean 4 `bv_decide` + `#print axioms` | Alive2 fixpoint     | none                |
| Div/mod by constant | mulhu magic (Granlund–Montgomery, exact O(1) validity test) | via InstCombine | — |
| CI integration| official composite `action.yml`  | manual                  | manual              |
| Interactive   | CLI + menu (EN/FR) + web playground | —                    | —                   |

### 1-click quick starts

```bash
# Optimize a whole Rust crate (isolated CARGO_TARGET_DIR, never touches
# your target/), certificate in proofs/aegis_certified.lean:
cargo-aegis /path/to/crate --emit-rust aegis_opt.rs

# Real-time web playground (localhost only, zero dependency):
aegis-playground --port 8000
```

In any GitHub repository:

```yaml
- uses: ZeroxLeVrai/Aegis-bv@main
  with:
    files: |
      kernel.ll
      math.ll
    profile: max        # eco | balanced | max | extreme
    max-cost: '6'
    lean-db: 'false'    # optional Lean 4 goldmine (strictly opt-in)
    vectorize-mem: 'true'
```

One-command Colab demo:

```python
!curl -fsSL -o /tmp/boot.py https://raw.githubusercontent.com/ZeroxLeVrai/Aegis-bv/main/boot.py && python /tmp/boot.py
```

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

- v25.0.0-alpha.1 (current, « Next-Gen Verified Superoptimizer »):
  integer division & modulo by constant via exact Granlund–Montgomery magic
  numbers — new `udiv`/`urem`/`mulhu` IR ops (cost 20/20/5) across
  ir/smt/emitcode/frontends, new `const_div` stage with a rigorously derived
  O(1) validity condition (two-residue exactness theorem, exhaustively
  validated on w=8 and heavily sampled on 16/32/64) covering both the
  "simple" and the "increment" scheme plus powers of two on 8–128 bits;
  exact DAG-cost e-graph extraction (`extract_dag_exact`, branch-and-bound
  with greedy fallback); `--bench-vs-llvm` hardware before/after gain via
  llvm-mca (fail-soft); `cargo-aegis` Rust crate optimizer (isolated
  CARGO_TARGET_DIR, Lean certificate, optional Rust emission); official
  reusable GitHub Action (`action.yml`); real-time web playground (`app.py`,
  100% stdlib, localhost-only, presets + C99/Rust/Lean side-by-side).
  v24.1.1 fixes included: solver-exhaustion boost retry, clean
  `SmtWatchdog._kill`, and `--rewrite-ir` never overwrites `--scan-file`
  when the paths differ.
- v24.1.0 (Solid Gold Edition): Colab-benchmark critical fixes — shared-DAG
  Lean 4 proofs now emit `let`-bindings instead of exponentially duplicated
  substitutions (`mul_315` `bv_decide` time collapses from ~71s to seconds),
  SSA register-name collision fixed when SLP-fuses two distinct pointers
  (`--vectorize-mem` now rewrites full `.ll` files, `define void` included),
  and the fast `logic` proof path is extended from 128 to 256/512 bits
  (differential check then direct Lean `bv_decide`, bypassing slow Bitwuzla
  at wide widths). RAM/CPU unlock: `SEEN_BITS_MAX` raised 22→30 in the Rust
  engine (`AtomicSeenTable` up to 1 billion slots ≈ 8 GB), seen-table size
  now bounded by the node budget, and `--retry-noseen` allowed at high node
  budgets. New hardware power profiles: `--profile {eco,balanced,max,extreme}`
  with `--max-ram-mb/--node-budget/--smt-budget` overrides (dependency-free
  hardware detection, translated telemetry). Optional Lean 4 formal goldmine:
  `--lean-db` (strictly opt-in, default off) proposes canonical BitVec
  identities from the Lean 4 stdlib / `lean-mlir` / *Hacker's Delight* —
  candidates are never trusted, only re-verified by the full oracle chain;
  `--sync-lean-db` imports external JSON packs on demand.
- v24.0.0: real hardware cost ranking via `llvm-mca`
  (`--mca-cpu`, fail-soft), vector widths 256 (AVX2) and 512 (AVX-512)
  proved by Lean 4 `BitVec 256/512` before any intrinsic is emitted
  (fail-closed), SLP memory coalescing scalar→`<4 x i32>`
  (`--vectorize-mem`, Lean-certified kernel), recursive `const_mul` inside
  the e-graph saturation (composite expressions like `(x*45)+(y*73)`),
  multithreaded Rust word engine (`--threads`), Lean counterexample bank
  (`cex_bank.json`), batch multi-width proving (`--prove-all-widths`),
  and a dynamic `v13.*` compatibility redirect (22 static shims removed).
- v23.0.0: certified in-place IR rewriting (`--rewrite-ir`),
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
aegis-bv --expr "(x * 45) + (y * 73)" --consts 0,1,45,73 --width 64
aegis-bv --expr "(x & 1) | ((x >> 1) & 1)" --width 256 --emit-simd-c out.c
aegis-bv --scan-file input.ll --rewrite-ir input.opt.ll --vectorize-mem
aegis-bv --expr "(x * 73)" --consts 0,1,73 --mca-cpu native
aegis-bv --expr "(x * 45)" --consts 0,1,45 --prove-all-widths --threads 4
aegis-bv --expr "(x * 315)" --consts 0,1,315 --profile extreme
aegis-bv --expr "(x + x) & 0xFF" --width 512 --profile max --max-ram-mb 2048
aegis-bv --expr "(x ^ y) & 1" --consts 0,1 --lean-db
aegis-bv --sync-lean-db lean_bitvec_db.json
```

**Fast mode is the default**: the CLI runs `--fast` unless `--exhaustive` is
given. Fast mode stops Rust/SMT as soon as a strict gain is found at stage 0
(the proof chain is unchanged — the gain is still fully re-proved). Pass
`--exhaustive` to force the complete search (Rust ∥ Bitwuzla even after a
stage-0 gain). `--fast` is still accepted for backward compatibility and is
mutually exclusive with `--exhaustive`.

**Hardware power profiles (v24.1.0)**: `--profile {eco,balanced,max,extreme}`
(default `balanced`) sizes threads, RAM cap, node budget, SMT budget and the
Rust seen-table from dependency-free hardware detection
(`os.cpu_count()` + `/proc/meminfo`). `extreme` additionally enables
`AEGIS_KB`, `AEGIS_ENGINE_MULTIWIDTH` and `AEGIS_SIMD_SYNTH`. Fine-tune any
profile with `--max-ram-mb <MB>` (node budget is re-scaled proportionally),
`--node-budget` and `--smt-budget`; a translated hardware-telemetry line is
printed before every optimization run.

**Optional Lean 4 goldmine (`--lean-db`, v24.1.0)**: strictly opt-in (default
off, or `AEGIS_LEAN_DB=1`). It only *proposes* canonical BitVec identities
(avg_floor/avg_ceil, byte swaps, signed/unsigned min/max, abs, De Morgan,
smears, mask/shift reductions — from Lean 4 stdlib, `lean-mlir` and
*Hacker's Delight*) matched by O(1) canonical fingerprints, and only when the
spec costs at least 4. A proposal is never trusted: it goes through the full
fail-closed chain (differential check + Bitwuzla + Lean 4 `bv_decide` +
`#print axioms`). Extend the catalog with `--sync-lean-db <pack.json>`
(imports into `~/.cache/aegis-bv/`, or `AEGIS_LEAN_DB_PATH`).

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

**Recursive `const_mul` in the e-graph**: during saturation, every e-node
`mul(x, c)` with a non-power-of-two constant `c > 1` is unioned with the
corresponding shift/add/sub chain (value-indexed steps, persistent cache),
so composite expressions such as `(x * 45) + (y * 73)` can be reduced from
stage 0. Chains are replayed through the standard oracle chain; nothing is
unioned without a replay-backed construction.

**Real hardware cost ranking (`--mca-cpu CPU`)**: candidate IR is compiled
to minimal LLVM IR and measured with `llvm-mca -mcpu=<cpu>`
(`native` supported via `llc`/`uname`, 5 s timeout); ranking keys are
`(block_rthroughput, total_cycles, abstract_cost)`. Fail-soft: if `llvm-mca`
is missing or errors, the abstract cost model is used and nothing else
changes. The oracle chain (Bitwuzla + Lean 4) is untouched.

**Wide SIMD 256/512 (fail-closed)**: widths 256 and 512 are supported
end-to-end (E-graph, `lut3` synthesis, Bitwuzla, Lean 4 `BitVec 256/512`,
AVX2/AVX-512 intrinsics emission). Intrinsics are emitted only after the
Lean 4 proof at that exact width succeeds.

**SLP memory coalescing (`--vectorize-mem`, with `--scan-file`/`--rewrite-ir`)**:
four contiguous scalar `i32` operations on the same base pointer are fused
into one `<4 x i32>` vector operation (`add`/`sub`/`xor`), with the packed
kernel certified by a dedicated Lean 4 theorem. Fail-closed: any unprovable
aliasing, ordering or alignment concern refuses the fusion.

**Multithreaded Rust engine (`--threads N`, env `AEGIS_ENGINE_THREADS`)**:
lock-free parallel depth-0 partitioning with a shared `AtomicSeenTable` for
the u8/u16/u32/u128 word engines (default: up to 8 workers, capped at 16).
Only the candidate search is parallelized — every candidate is still fully
re-proved by the Python oracle chain.

**Lean counterexample bank**: when the Lean judge returns `CEX`, the
counterexample is recorded in `cex_bank.json` and reused by later SMT
searches (persistent, FIFO-capped, fail-soft).

**Batch multi-width proving (`--prove-all-widths`)**: after a scalar
optimization is proved, the rule is additionally proved at widths
8/16/32/64 and recorded in `learned_rules.json` with only the widths
actually proved OK (fail-closed — no universality claim).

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
