# Aegis-bv

English | [Français](README.fr.md)

[![CI](https://github.com/ZeroxLeVrai/Aegis-bv/actions/workflows/ci.yml/badge.svg)](https://github.com/ZeroxLeVrai/Aegis-bv/actions/workflows/ci.yml)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](LICENSE)
[![Lean 4.28.0](https://img.shields.io/badge/Lean-4.28.0-blue.svg)](https://lean-lang.org)
[![PyPI](https://img.shields.io/pypi/v/aegis-bv)](https://pypi.org/project/aegis-bv/)

Aegis-bv is a lightweight, multi-width bitvector superoptimizer
(8/16/32/64/128 bits) for LLVM IR and bitvector code on x86-64, ARM64 and
RISC-V. Given a specification, it discovers a cheaper equivalent program
from scratch (CEGIS — e-graph saturation and equality-saturation-inspired
search) and certifies the equivalence with formal verification: Lean 4
`bv_decide`, followed by a `#print axioms` audit on a strict whitelist.
No Mathlib, no `sorry`.

> **Status: pre-alpha (`0.6.8`).** The API, CLI surface and output formats
> are still unstable and may change at any time. Every `PROVED` result is a
> complete Lean 4 proof — but expect rough edges, and pin the exact version
> if you depend on it.

## Quickstart

```bash
pip install aegis-bv
aegis-bv --expr "(x * 73)" --consts 0,1,3,73 --max-cost 4
```

This runs the superoptimizer on a small bitvector expression. For LLVM IR,
solver settings, and Lean proof artifacts, see [Installation](#installation)
and [Usage](#usage).

## Aegis-bv 0.6.8 — Certified Finalization & Measured Frontiers

### What's new

- **Real `uops.info` XML import and port-aware extraction.** `uops_info.py`
  reads measured latency, throughput, uops, ports and operands, keeping IACA
  data distinct from hardware measurements. `--uarch-xml` is available in the
  CLI and `opt-aegis`; invalid or missing files report `UNAVAILABLE`. The
  `--uarch-extract` kernel charges a deterministic port-congestion heuristic
  using scaled integer costs, with a Python/Rust differential regression test.
- **Certified IEEE-754 subset.** `llvm.fabs`, unary `fneg` and `llvm.copysign`
  are lowered to bitcasts and masks for binary16/32/64, with generic Lean
  `bv_decide` proofs over `sign/exp/mant`. Constant normal `fadd`/`fmul` cases
  in binary16/binary32 are also certified when their result is exact. Decimal
  constants must be exactly representable in the target format; unsupported
  flags and non-exact decimal forms are refused. The general variable
  IEEE-754 frontend remains `PARTIAL`.
- **Bounded `noalias` memory loops.** Guarded constant-trip loops of 4–16
  iterations over 8/32-bit elements can be unrolled with a Lean final-buffer
  certificate. Constant-index loops then reuse the existing inter-iteration
  store→load forwarding. Dynamic bounds and unknown aliases remain refused.
- **Reproducible corpus harness.** `benchmarks/corpus_suite.py` reports frontend
  coverage, real Lean proof counts and cost regressions. Nanosecond gains are
  calculated only when baseline and candidate `aegis_bench` JSON files are both
  supplied; otherwise they remain explicitly unavailable.

### Verification

- **1415 tests run — OK (4 skips)** with Lean 4.28.0 and Bitwuzla 0.11.1.
- Real `uops.info` XML validation, Python/Rust port-aware extraction and
  `aegis_bench` JSON comparison checks pass.
- IEEE-754 and bounded-memory certificates are checked by Lean with
  `#print axioms`; no general IEEE or CRC32/xxHash proof is claimed.

## Aegis-bv 0.6.7 — Ambitious Memory, IEEE-754 Reference & SIMD

### What's new

- **Symbolic memory forwarding.** `mem_sym.py` now forwards stores and removes
  redundant loads when two GEPs have the same base, identical typed SSA index,
  GEP type and flags. Different indices, incompatible types and cross-block
  candidates remain conservatively refused.
- **AC rebuild fusion.** `EGraph._merge_ac_classes` merges existing classes when
  normalization makes their AC signatures identical, with cycle guards and a
  dedicated regression test.
- **Extended IEEE-754 reference kernel.** `ieee754.py` adds exact `sub`, `div`,
  `sqrt` and `hypot` operations for binary32/binary64, with single round-to-nearest-even,
  subnormals, signed zeros, infinities and NaNs. This is a reference kernel, not
  yet a Lean-certified IR frontend.
- **Canonical SIMD permutations.** `vperm32` padding bits are canonicalized in
  one shared implementation used by the C and Rust emitters. All 256 128-bit
  masks are tested, with wide lane-crossing samples and native intrinsics.
- **0.6.7 roadmap.** `docs/ROADMAP-0.6.7.md` separates delivered work from
  `PLANNED` horizons: full mutable memory, Lean IEEE-754 frontend, two-source
  shuffles, Gröbner/LRAT and native certified backends are not claimed as done.

### PyPI

```bash
pip install aegis-bv==0.6.7
```

### Verification

- 1385 tests run — **OK (62 environment-dependent skips)**.
- Memory tests cover identical/different symbolic indices, type and flag
  mismatches, and cross-block refusal.
- IEEE-754 tests cover special values, subnormals, midpoint rounding and
  randomized differential samples.
- SIMD tests cover every 128-bit mask and representative 256/512-bit masks.
- Lean 4 and Bitwuzla integration checks remain required in CI.

All transformations remain generators re-verified against the original
specification. Lean 4, the TCB and the proof/oracle chain are not weakened.

## Aegis-bv 0.6.6 — Certified Core Performance

### What's new

- **AC hash-consing.** Associative/commutative e-nodes share classes without
  changing their binary IR representation. In the focused six-permutation
  measurement, the graph dropped from 10 to 8 classes and all terms shared one
  root; this is a local measurement, not a universal 10× promise.
- **Kernighan 64-bit proofs by bytes.** The popcount loop now uses eight isolated
  byte slices, a proved 8→64-bit lift and `toNat + omega` assembly instead of the
  monolithic 64-bit SAT certificate that timed out. The complete certificate was
  accepted by Lean 4.28.0 with the existing axiom whitelist.
- **Fail-closed search and proof caching.** The LSB cut is restricted to final
  states, and the Lean memo is enabled by default except under strict TCB mode.
  The Rust extractor also supports a persistent framed worker with subprocess
  and Python fail-soft fallbacks (`AEGIS_RUST_SERVER=0` disables it).
- **Contextual micro-architectural fusion.** `--uarch-extract` accounts for a
  single-use `shl 1/2/3 + add` pattern as a fused LEA/shNadd/add-lsl heuristic;
  multiple uses and other shift amounts keep separate costs.
- **Consistent release metadata.** Package, CLI, README, changelog and release
  tests are aligned on `0.6.6`.

### PyPI

```bash
pip install aegis-bv==0.6.6
```

### Verification

- 1369 tests pass locally, with 62 environment-dependent skips.
- The 64-bit Kernighan certificate is checked with Lean 4.28.0.
- Rust extraction is checked against the Python reference, including persistent
  worker and uarch modes. Lean 4 and Bitwuzla integration checks remain required
  in CI.

All transformations remain generators re-verified against the original
specification. Lean 4, the TCB and the proof/oracle chain are not weakened.

## Aegis-bv 0.6.4 — Unified Architectural Pivot

### What's new

- **Polynomial and arithmetic reduction.** Modular Horner normalization,
  equal-coefficient factorization and the `poly → constmul` chain reduce dense
  arithmetic before SMT/Lean. Constant multiplications become shifts whenever
  this gives a strict cost improvement.
- **Memory lifting.** Read-only `noalias` loads with constant or typed symbolic
  GEP indices become fresh typed inputs. Aliasing is restricted to the same
  block and the same load type; the original LLVM loads remain unchanged.
- **Multi-input proof routing.** `hlt`…`hlt6` bounds cover signatures with 1–6
  inputs. Linear polynomial candidates use `toNat + omega`, including batch
  certification; nonlinear and unsupported bitwise cases remain fail-closed.
- **Optional micro-architectural extraction.** `egraph_extract.rs
  --uarch-extract` can use approximate `uarch_twin` latencies as a heuristic.
  Lean 4 remains the only final judge.
- **Consistent release metadata.** The package, `pyproject.toml`, README,
  changelog and release tests are aligned on `0.6.4`.

### PyPI

```bash
pip install aegis-bv==0.6.4
```

### Verification

- 1332 tests pass locally, with 61 environment-dependent skips.
- Golden verdicts are conform.
- Lean 4 and Bitwuzla integration checks remain required in CI.

All transformations remain generators re-verified against the original
specification. Lean 4, the TCB and the proof/oracle chain are not weakened.

## Aegis-bv 0.6.3 — community workflows & fail-soft integrations

- **Source workflows.** `--emit-patch` generates an unified Git patch from a
  proven pure C/Rust function; `--suggest-assumes` turns CEX values into
  conditional C/Rust/LLVM assumptions; `--audit-rewrite` compares two pure
  implementations and returns either a formal result or an exact counterexample.
- **Surgical search.** `--hot-only` filters C/Rust/LLVM functions marked hot;
  `--smt-portfolio` races configurable Kissat/CaDiCaL seeds with the existing
  Bitwuzla fallback; `--ai-propose` accepts only candidates from an explicitly
  configured local model (`AEGIS_AI_COMMAND`) and keeps them `UNPROVED` until
  the normal oracle chain certifies them.
- **Official rules and compiler exports.** `--sync-lean-db official` accepts a
  local pack configured by `AEGIS_OFFICIAL_DB_PATH`, but only entries carrying
  `LEAN_OK` and a proof hash. `--export-compiler-rule` exports InstCombine/ISLE
  templates from proved rules for human review.
- **Developer workflows.** `aegis-watch` polls local C/Rust/LLVM/WAT sources;
  `--deobfuscate-mba` reduces supported MBA patterns; the WAT frontend accepts
  the certified SIMD128 subset (`i32x4.add/sub`, `v128` bitwise ops and
  `i8x16.swizzle`); `--energy-report` exposes analytical pJ estimates and
  `--emit-edge-tests` writes C/Rust edge tests only after a Lean proof.
- External models, official packs and solver binaries are optional. Missing
  dependencies produce explicit `UNAVAILABLE` diagnostics; no unproved artifact
  or certificate is invented.
- **Performance without weakening proofs.** The Rust engine and frontend retain
  `-O3` with fat LTO, native binaries are stripped, IR variants differing only
  in an unused immediate field are proved once, and the Colab menu initializes
  only once.
- **Consistent release metadata.** `--version` and benchmark JSON reports read
  the package version from `aegis_bv/_version.py`, including direct-script
  execution.

For the optional adapters, set `AEGIS_AI_COMMAND` to a local JSON-producing
model command, `AEGIS_OFFICIAL_DB_PATH` to a validated pack, and
`AEGIS_KISSAT_CMD` / `AEGIS_CADICAL_CMD` to solver commands (`{seed}` is
substituted when present). Source patches currently accept expression-bodied
functions with fixed-width integer parameters; unsupported forms are refused.

## Aegis-bv 0.6.2 — verified toolchain, audited Lean memo & CI CLI

- **Toolchain fingerprint and cache salt.** `toolchain.py` records the
  project/Python/Lean/Bitwuzla/Rust/Clang versions and salts verdict-cache
  keys with the tools that participate in the proof. A Lean or Bitwuzla
  change causes a cache MISS, never a trust; `--self-test` reports missing
  tools honestly.
- **Audited Lean memo and faster races.** `AEGIS_LEAN_MEMO=1` replays only
  real Lean OK proofs (never CEX/FAIL/timeout), is disabled under
  `--strict-tcb`, and traces `memo_replay`. Rust ∥ SMT races stop early when
  `best_known <= lower_bound`; `AEGIS_PERF_TRACE=1` enables timing spans.
- **CI-friendly CLI.** `--require {proved,candidate,any}` filters exit codes:
  candidates can be accepted without writing an unproved artifact, while
  integrity and export errors remain failures. JSON reports include the
  `toolchain` fingerprint. Rust fast compilation, process cleanup and the
  `feistel1` golden fixture are updated as well.

## Aegis-bv 0.6.1

Roadmap 0.6.1 — frontend generalization & synthesis on real code:

- **P0 — Real Clang/LLVM compatibility.** Numeric anonymous labels
  (`4:`, `6:`, `8:`) from Clang 18+ `-O0` + mem2reg are recognized by
  `lift_diamonds` and lifted to branchless `select`. `llvm.cttz` /
  `llvm.ctlz` intrinsics are lowered to pure IR (binary search +
  `select`, widths 8/16/32/64) — essential for compression, bitmaps
  and hashing. Rust parser/extract kernels are **on by default**
  (fail-soft fallback to Python; disable with `AEGIS_RUST_PARSE=0` /
  `AEGIS_RUST_EXTRACT=0`), ~2× faster parsing/extraction on large `.ll`.
- **P1 — Dynamic loops & codec certification.**
  `--extract-loop-bodies` extracts and optimizes the pure computation
  segments inside dynamic-bound loops (via AST) while preserving loop
  control flow — loop functions are no longer rejected.
  `--prove-inverse ENCODE DECODE` submits two single-block pure SSA
  LLVM IR functions (unary, widths 8/16/32/64) and automatically
  generates the theorem `decode (encode x) = x` verified by `bv_decide`
  in Lean 4, guaranteeing lossless codecs, serialization and
  bit-packing (general SSA DAG composition; fail-closed: multi-block,
  memory, calls or unsupported forms are explicitly refused).
- **P2 — Arithmetic synthesis & advanced vectorization.** BMI2
  instructions (`pext`/`pdep`/`bzhi`) added to the scalar IR with
  reference evaluation semantics, hardware costs, and x86
  micro-architectural lowering (fail-closed elsewhere). Memory
  coalescing: new `(64, 2)` → `<2 x i64>` shape (align 8), and
  `align 1` allowed when the base pointer carries `noalias`.
  Recursive `const_mul` propagation is in place via
  `_union_const_mul_chain` in `egraph.py`.

Builds on 0.6.0 by porting the two measured Python bottlenecks to Rust
kernels (now **on by default**, fail-soft fallback to the Python
reference — the TCB and the Lean 4 judge are unchanged):

- **`ll_parser.rs` — in-process LLVM IR parser (P0).** Fuses lexer +
  recursive-descent parser into a single Rust binary; types are
  interned in a single JSON `types` table (index references) and JSON
  keys are shortened, cutting the payload. Measured on a 673 Ko fixture:
  **×1.9 end-to-end** (−47 % time), **×5.7** for the raw kernel. Wired
  into `ll_ast.py` behind `AEGIS_RUST_PARSE=1` (size threshold 4096
  bytes, JSON→dataclass hydration with fallback).
- **`egraph_extract.rs` — DAG-aware e-graph extraction (P1).** Faithful
  port of the optimized Python algorithm (Dijkstra lower bounds +
  memoized exact-cost solve), with a flat-vector kernel. Activation
  threshold measured at 256 classes (`AEGIS_RUST_EXTRACT=1`): below it
  Python is faster end-to-end (fixed ~5 ms subprocess); above it, on
  large saturated e-graphs where Python blows up, Rust takes over.
- **Hardening (P3).** Single version source `_version.py` (`0.6.1`);
  playground POST body capped at 64 KiB (HTTP 413) and optimize
  guarded by a semaphore (HTTP 429); Windows RAM detection via
  `GlobalMemoryStatusEx`; new Rust kernels added to the PyPI wheel and
  verified in the publish workflow.
- **CI.** Under qemu-user (`AEGIS_EMULATED=1`, riscv64 job) Rust kernels
  are **not compiled on the fly** (emulated rustc is too slow) —
  fail-soft fallback to the Python reference; the `push` trigger is
  restricted to `main` to eliminate the duplicate parallel push +
  pull_request runs on a PR (qemu CPU contention).

## Aegis-bv 0.6.0

Aegis-bv is a 1-click verified-superoptimizer ecosystem:
constant division/modulo by Granlund–Montgomery magic numbers (`udiv`/`urem`
cost 20 → 6–15, widths 8/16/32/64 + pow2 up to 128), bounded DAG-aware
e-graph extraction (branch-and-bound), hardware before/after benchmarking
(`--bench-vs-llvm` via llvm-mca), a native Rust crate optimizer
(`cargo-aegis`), a reusable GitHub Action, a real-time web playground,
faithful narrow-width lowering (i8/i16/i32 proved inside the 64-bit IR),
an open pure-std Rust benchmark harness, and a CI job that proves the
repo's own C corpus compiled by the runner's real clang — everything
fail-closed, everything Lean 4-certified.

**On PyPI** (`0.6.7`): [`pip install aegis-bv`](https://pypi.org/project/aegis-bv/) —
zero runtime dependencies, Rust kernels and locales shipped in the wheel;
every GitHub release publishes to PyPI automatically (Trusted Publishing,
no stored token).

### 1-click quick starts

**0.6.0** (< 150 MB footprint, zero Python dependencies beyond the
stdlib):
- **Full LLVM AST parser in pure Python** (`ll_ast.py`): tokenizer +
  recursive-descent AST covering 100 % of `clang -S -emit-llvm` syntax
  (structs, `<N x i8>` vectors, multi-edge phis, `getelementptr`,
  metadata) — pure-DAG patterns that regex passes miss are now discovered
  and rewritten by `opt-aegis`. Scope note: 100 % is SYNTAX coverage for
  AST recognition; EXECUTION semantics remain an acyclic linear-SSA subset
  (`getelementptr` is lowered to pure address arithmetic since 0.5.3 —
  pointers are 64-bit BitVecs, `base + Σ idx·sizeof` mul/add, with structs,
  non-i64 indices and pointer arithmetic still rejected fail-closed;
  `br`/`phi` are lowered for ACYCLIC diamonds since 0.5.3 — phi becomes a
  select, arms are emitted sequentially with fresh SSA names, loops/
  back-edges are rejected explicitly, proved only for pure islands).
- **Alive2 semantics in Lean 4** (`llvm_flags.py`): every register is a
  pair `(val : BitVec w, poison : Bool)`; the poison refinement theorem
  (nsw/nuw/exact/disjoint) is proved by `bv_decide`, no Z3, no C++.
- **Symbolic memory** (`mem_sym.py`): store-load forwarding, redundant
  load elimination and `getelementptr inbounds` arithmetic — rewriting
  happens ONLY when the Lean certificate of the memory model
  (`mem : BitVec 64 → BitVec 64`) is proved (fail-closed, without Lean:
  no memory rewriting). 0.5.0 adds `noalias`-based forwarding between
  distinct base pointers and constant lookup-table folding.
- **Constant lookup-table folding** (`ll_ast.py` + `mem_sym.py`): loads
  from `constant [N x iT]` globals with a provably in-bounds index are
  rewritten into pure bit-level select trees, optimizable and Lean-4
  certifiable (Base64/UTF-8/CRC-style LUTs).
- **Inter-procedural inlining & stack SROA** (`ll_ast.py` + `mem_sym.py`):
  pure same-module callees are inlined (fresh SSA renaming, recursion
  rejected fail-closed) before pure-island discovery; non-escaping
  single-block `alloca` scalars are promoted to direct SSA values
  (certified by the Lean 4 memory model, `store_load_fwd`).
- **Symbolic loop idioms** (`ll_ast.py`): closed-form O(1) reduction of
  symbolic-counter loops (linear accumulation `acc0 + N*C`) and the
  Kernighan `popcount` loop, lowered to a call-free SWAR chain proved by
  Lean 4 `bv_decide` on 32/64 bits.
- **Next-generation SLP** (`mem_vec.py`): coalescing beyond `<4 x i32>` —
  `<8 x i32>` (256-bit, `align 32`) and `<16 x i8>` (128-bit, `align 16`)
  with dedicated Lean 4 kernels (`memvec_v8i32_*`, `memvec_v16i8_*`);
  horizontal reductions `vhadd32`/`vhxor32` and the per-lane sign-mask
  select `vselect32` on 128/256/512 bits, emitted as AVX2/AVX-512
  (`_mm256_blendv_epi8`, `_mm512_mask_blend_epi32`) and NEON (`vbslq_s32`)
  intrinsics.
- **Persistent Lean 4 server** (`lean_server.py`, LSP stdio): proofs in
  ~50 ms instead of 4–7 s; transparent subprocess fallback on any
  incident (`AEGIS_LEAN_SERVER=0` to disable).
- **Rust NEON** (`emit_simd.py`): `#[cfg(target_arch = "aarch64")]`
  emission (`vqtbl1q_u8`, `vcltq_s8`) when ops are NEON-safe, x86 path
  preserved; pre-proof candidate ranking by cycles (`--arch`, never a
  judge).
- **Multi-core native search** (`engine.rs`, pure `std`): the
  enumerative search is parallelized with `std::thread::scope` over the
  CPU count from the active profile, with deterministic canonical
  collection of candidates and immediate CEGIS counterexample
  propagation to every worker.
- **Real-cycle final selection**: when several equivalent candidates are
  proved, the top pick is ranked by `llvm-mca` `Block RThroughput` and
  total cycles (analytic tie-break, fail-soft) instead of IR opcode count
  alone.
- **Bidirectional KnownBits/DemandedBits** (`kb_ext.rs` + `egraph.py`):
  known-zero/one bits propagate bottom-up while demanded bits propagate
  top-down, pruning redundant masks and useless extensions before the
  heavy search even starts.
- **Drop-in compiler mode (`--compile-c`)**: `aegis-bv --compile-c
  input.c -o output.c --emit-pcc proofs.json` compiles with
  `clang -O1 -S -emit-llvm`, extracts and optimizes the pure islands
  (constant tables, diamonds, small loops), certifies every rewrite with
  Lean 4, and emits optimized C plus its Proof-Carrying Code pack —
  fail-closed: any unproved island is emitted unchanged.

- **Faithful narrow-width lowering (0.5.6/0.5.7)**: `i8`/`i16`/`i32`
  operations are zero-extended into the 64-bit IR and masked at their
  width (binops, shifts, unsigned icmp, select; parameters masked at
  block entry, constants reduced at their width); `ashr iN` goes through
  an exact sign-extension and signed `icmp` through per-operand
  sign-extension — the `mul i32`-style output of real clang is extracted
  and PROVED, not refused. `i128` scalars remain the single documented
  width refusal.
- **SPEC acyclic extractor** (`benchmarks/spec_extract.py`): per-function
  fail-closed classification of a real clang-generated `.ll` tree
  (loops/memory/calls rejected with file:line), pure-block extraction,
  optional `--prove` full pipeline, identical-block dedup (one pipeline
  pass per unique content, result replicated with explicit `dedup`
  flags), `--jobs auto`, `--functions` targeting, `--out-dir`, JSON
  schema `aegis_spec/2`, CSV/SARIF outputs.
- **Open benchmark harness** (`benchmarks/aegis_bench`, pure-std Rust):
  8 public-domain kernels (BLAKE3-style, xxHash, Speck, ChaCha20, CRC32,
  Base64, Lehmer, fmix64) measured in real time (median ± MAD),
  cross-platform, JSON `aegis_bench/1` + Markdown; compiled and
  smoke-run by the `bench-rust` CI job, which also proves the repo's C
  corpus end to end (`clang-corpus` job: clang → extract → Lean 4.28.0
  + Bitwuzla → fail-closed invariants re-checked).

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
  known-bits analysis; bounded DAG-aware extraction counts repeated immediate
  child classes once. It can still overcount deeper subgraphs shared by
  distinct child classes; exhausting its state budget falls back to greedy
  extraction, so global DAG minimality is not guaranteed.
- **Rust engine** (`-O3 + LTO fat + panic=abort`, no Cargo): 16-lane L1
  evaluation first, dead-register cuts, canonical ordering, sound
  neutral/absorbing rewrites, extended cancels, lock-free shared dedup
  table, multi-width word engines (8/16/32/128), native const-mul chains.
- **SMT**: Bitwuzla QF_BV symbolic equivalence, strict free-magic-constant
  ordering, watchdog with persistent worker.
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
- **TCB guard**: every Lean proof is checked against the exact artifact,
  allowlisted axioms, and zero `sorry`; malformed IR is rejected before
  proof. A native Rust guard may accelerate validation, but disagreement
  with the Python reference disables it. Disabling the native kernel only
  affects performance; verification is never relaxed. Every `run_lean` /
  `certify_ex` call prints one `[TCB]` line on stderr (`audit=OK`, `REJECT`
  for a final negative decision, `PENDING`/`SKIP` for non-final states),
  and the pipeline prints a `[TCB] pipeline … verdict=PROVED|REJECTED`
  summary on both PROVED and FAILED. In that summary, `audits=N` counts
  TCB audit records — one per audited `run_lean`/`certify_ex` invocation
  (each such invocation prints its own `[TCB]` line); the `pipeline`
  summary line itself is not an audit and is not counted. `--strict-tcb`
  (or
  `AEGIS_STRICT_TCB=1`) refuses a PROVED with zero TCB audits, and refuses
  a fast-path PROVED (search truncated by `--fast`): alone it implies an
  exhaustive search; combined with an explicit `--fast`, a fast-path PROVED
  is rejected (`FAILED`, exit code 2, reason `strict_fast_path_refused`).
  Strict mode applies to both fresh proofs and cache hits: a cache entry
  produced under a truncated (fast) search — or of unknown production mode,
  for entries written before this field existed — is refused under strict
  mode (`--fresh-cache` rebuilds it exhaustively). Cache entries now record
  the producing search mode: an exhaustively produced hit is reported as
  `CACHED_EXHAUSTIVE`, and every cache hit prints a
  `[TCB] pipeline … verdict=CACHED|CACHED_EXHAUSTIVE` line.
- **Omega meta-cognitive loop** (`--omega-brain`): generators, judge and
  memory cooperate through bounded budgets and a SHA-256 integrity chain,
  with a fail-closed JSON report and exit codes `0/1/2`.
- **Micro-architectural twin** (`--arch`): ranks already proved candidates
  for x86-64, arm64 or riscv using scalar/vector estimates. It affects
  ranking only and can never turn a failed proof into success.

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
- **Omega integrity**: `--omega-brain` writes machine-readable evidence for
  source, candidate, judge and audit, while `--arch` adds an estimation-only
  micro-architectural report behind the proof chain.
- **Lean proof cost by width**: Lean 4 `bv_decide` time is not yet benchmarked
  systematically in CI. As a rough operational expectation, 8–32-bit proofs
  typically range from sub-second to seconds, 64-bit proofs from seconds to
  minutes, and 128-bit proofs may take minutes or reach a timeout, depending
  on expression shape and proof DAG size. These are non-guaranteed ranges,
  not performance commitments.

## Roadmap

- 0.6.8 (current): certified IEEE-754 and bounded-memory subsets, port-aware
  `uops.info` extraction, reproducible corpus reporting and explicit remaining
  frontiers in [the roadmap](docs/ROADMAP-0.6.8.md);
- 0.6.7: symbolic memory forwarding, AC rebuild fusion, exact
  IEEE-754 sub/div/sqrt/hypot reference kernels and canonical SIMD permutations;
  larger horizons remain
  explicitly `PLANNED` in [the roadmap](docs/ROADMAP-0.6.7.md);
- 0.6.6: AC hash-consing, byte-sliced Kernighan proofs, persistent
  Rust extraction, final-state LSB cutting and contextual uarch fusion; all
  candidates remain Lean-certified and fail-closed;
- 0.6.4: unified memory/polynomial preprocessing, linear `omega`
  routing for multi-input batches, `poly → constmul` chaining and optional
  micro-architectural e-graph extraction; all candidates remain Lean-certified;
- 0.6.3: source patches and counterexample-driven assumptions,
  rewrite auditing, hot-only scanning, official-pack validation, SAT
  portfolio, opt-in local AI proposals, local watch mode, compiler-rule
  exports, MBA deobfuscation, certified Wasm SIMD subset, energy reports and
  edge-test export; external assets remain fail-soft;
- 0.6.2: verified toolchain fingerprint and cache salt, audited
  process-local Lean memo, early Rust/SMT race termination, opt-in
  `perf_trace`, `--self-test`, `--require {proved,candidate,any}`, toolchain
  fingerprints in JSON reports, faster Rust CI compilation and cleaner
  Lean/SMT worker shutdown; [changelog](CHANGELOG.md);
- 0.6.1: frontend generalization & synthesis on real code —
  numeric anonymous labels (Clang 18+ `-O0`), `llvm.cttz`/`llvm.ctlz`
  lowering to pure IR (i8→i64), `--extract-loop-bodies` (AST extraction
  of pure segments inside dynamic loops), `--prove-inverse` (Lean 4
  `decode(encode(x)) = x` theorem by `bv_decide`), BMI2 instructions
  (`pext`/`pdep`/`bzhi`), memory coalescing `<2 x i64>` with `noalias`
  align 1; Rust parser + e-graph extraction kernels **on by default**
  (`AEGIS_RUST_PARSE`/`AEGIS_RUST_EXTRACT`, fail-soft fallback to
  Python, `×1.9` end-to-end on large .ll); CI perf: optimal-spec
  short-circuit (0 s), dense-spec SMT/Rust caps (15 s/60 s), per-profile
  `engine_timeout`, `MAX_INPUTS` 4, real-time progress feedback,
  inter-process Rust compile lock — **clang-corpus 11 min → 1 min 55 s
  (÷6)**; hardening (unique version source, playground 413/429 guards,
  Windows RAM detection, PyPI wheel kernels); [changelog](CHANGELOG.md);
- 0.6.0: Python→Rust workstream, measured first — `ll_lexer.rs`
  kernel (first brick of the Rust LLVM IR parser; opt-in `AEGIS_RUST_LEX=1`,
  canary-checked, fail-soft fallback), dead-code audit (0 orphan module,
  vulture clean), [roadmap](docs/ROADMAP-0.6.0.md);
- 0.5.9: PyPI packaging — automatic publication from GitHub releases (trusted publishing OIDC, no stored token), complete wheel and sdist (all Rust kernels + locales embedded, MANIFEST.in);
- 0.5.8: speed and targeted use — identical-block dedup in
  `spec_extract` (same prog/consts/arity ⇒ same theorem: one pipeline
  pass per unique content, result replicated with explicit `dedup`
  flags — the replicated status is the real proof's status, never
  invented; `--no-dedup` to disable), `--jobs auto` (CPU count, capped
  at 8), `--functions f1,f2` targeted extraction, JSON schema
  `aegis_spec/2` (`meta.jobs/dedup/functions`, `summary.blocks_unique/
  dedup_saved`), and a real-clang CI job (`clang-corpus`): the repo's C
  corpus is compiled by the runner's clang, proved with Lean 4.28.0 +
  Bitwuzla, and the fail-closed invariants are re-checked end to end.
- 0.5.7: complete faithful narrow-width lowering — `i8`/`i16`/`i32`
  operations are zero-extended into the 64-bit IR and masked at their width
  (binops, shifts, unsigned icmp, select; parameters masked at block entry,
  constants masked at their width), so `mul i32`-style clang output is
  extracted and proved instead of refused; `ashr iN` is lowered through an
  exact sign-extension and signed `icmp` through per-operand sign-extension;
  `i128` scalars remain the single width refusal (documented debt), now
  classified `largeur`. Extended IR fuzzing (ashr + signed icmp against an
  independent LLVM-semantics reference) and regenerated golden verdicts;
  the open Rust benchmark harness compiles and smoke-runs in CI.
- 0.5.6: unified resource knobs across every entry point, `spec_extract
  --jobs N` + opt-in `--cache`, roadmap document
  ([docs/ROADMAP-0.5.6.md](docs/ROADMAP-0.5.6.md)).
- 0.5.5: performance and hygiene — dead code measured and
  removed (the opt-in SMT location encoding: +2.4 % Bitwuzla time, no
  synthesis gain, deleted with its hook and tests), benchmark `--jobs N`
  (opt-in ProcessPoolExecutor pre-computation of the pipeline stage with
  engine_threads=1 per worker — N benches in parallel beat N/2 sequential
  at 2 threads on small hosts; default 1 = sequential, unchanged),
  benchmark `--cold` mode (0.5.4 follow-up documented), SPEC acyclic
  extractor (`benchmarks/spec_extract.py`: per-function fail-closed
  classification — loops/memory/calls rejected explicitly with
  file:line — pure-block extraction, optional `--prove` full pipeline,
  reproducible JSON + Markdown outputs), version alignment.
- 0.5.4: fail-closed reporting fix in the [TCB] pipeline line
  (a rejected candidate's Lean FAIL status no longer leaks into a PROVED
  line; the proved candidate's own audited status is always shown),
  full `icmp` predicate decomposition in the frontend (`ne`, `ugt`,
  `uge`, `ule`, `sge`, `sgt`, `sle` lowered to `eq`/`slt` + `xor 1`, so
  `if (x != y)` and signed/unsigned comparisons in real clang output
  are accepted), ARM64 host support (CPU detection via `/proc/cpuinfo`
  mapping Cortex-X4/A720/A520/N2/A78/A76 to llvm-mca targets;
  `arm64_cortex_a720`/`a520`/`x4` architecture aliases; native ARM64
  CI job running the core suite; ARM64 host measurements in
  [docs/arm64.md](docs/arm64.md)), benchmark `--cold` mode (clears the
  Rust engine and proof caches for honest cold-start timings), version
  alignment.
- 0.5.3: `getelementptr` lowered to pure address arithmetic
  in the scalar frontend (pointers as 64-bit BitVecs; `inbounds` accepted
  as a documented choice — equivalence-preserving rewrites never add an
  inbounds hypothesis) and `br`/`phi` lowered for acyclic diamonds
  (phi → select, multiple simultaneous phis, empty-arm triangles, chains
  of diamonds; loops/back-edges rejected explicitly with
  `loop/back-edge not modeled`; `cfg=linear|diamond` field in the [TCB]
  pipeline line), fix for conv/freeze after a binary op
  (use-before-def), benchmark-panel speed (SMT-hard fmix64 blocks
  opt-in), dedicated ll_ast/mem_sym test coverage, option-matrix
  documentation, version alignment.
- 0.5.1: inter-procedural inlining of pure callees, stack SROA
  for non-escaping allocas, symbolic loop idioms (linear accumulation,
  Kernighan SWAR popcount), wide SLP (`<8 x i32>`, `<16 x i8>`), horizontal
  reductions (`vhadd32`/`vhxor32`) and vectorial masks (`vselect32`).
- 0.5.0: benchmark-driven fixes (native-assembly llvm-mca
  metrics, fail-soft SIMD SMT encoding, restructured Lean constant-division
  lemmas, profile-wired SMT budgets), multi-core Rust search, constant
  lookup-table folding, real-cycle final selection, bidirectional
  KnownBits/DemandedBits pruning, and the `--compile-c` drop-in compiler
  mode with Proof-Carrying Code packs.
- 0.4.x: Granlund–Montgomery constant division/modulo (restructured Lean
  lemmas), zext/sext/trunc casts, `noalias` memory forwarding, CEGIS
  counterexample injection, adaptive resource profiles.
- 0.1.0–0.3.0: exact DAG e-graph extraction, `--bench-vs-llvm`,
  `cargo-aegis`, reusable GitHub Action, web playground, Omega
  meta-cognitive orchestration, TCB guards.
- Full history: see [CHANGELOG.md](CHANGELOG.md).

## Installation

```bash
pip install aegis-bv        # from PyPI — zero runtime dependencies
aegis-bv --expr "(x * 73)" --consts 0,1,3,73 --max-cost 4
aegis-menu

# development, from a repo checkout:
pip install -e .            # aegis_bv package + entry points
```

Language: `aegis-bv --lang en` (or `--lang fr`); the interactive menu asks
once (`1` English / `2` Français), stores the choice in `~/.aegis_lang`, and
only downloads the selected `aegis_bv/locales/<lang>/strings.json` file on
demand. Machine statuses (`PROVED`, `CACHED`, `CANDIDATE`, `FAILED`,
`BUDGET_EXHAUSTED`, …), JSON keys and emitted Lean code are never translated.

Note: the `benchmarks/` directory is a development-only harness (it imports
the package from a repo checkout); it is intentionally NOT packaged in the
wheel — run it from a git clone, not from an installed distribution.

## Usage

```bash
aegis-bv --expr "(x ^ y) & 1" --consts 0,1
aegis-bv --spec spec.txt --width 32 --max-cost 5
aegis-bv --ll input.ll --ll-flags
aegis-bv --expr "(x * 5) & 0xF" --consts 0,1 --free-consts 1 --width 64
aegis-bv --expr "(x + x) & 0xFF" --width 128 --prove-optimal
aegis-bv --expr "(x * 45) + (y * 73)" --consts 0,1,45,73 --width 64
aegis-bv --expr "(x & 1) | ((x >> 1) & 1)" --width 256 --emit-simd-c out.c
aegis-bv --scan-file input.ll --rewrite-ir input.opt.ll --vectorize-mem
aegis-bv --expr "(x * 73)" --consts 0,1,73 --mca-cpu native
aegis-bv --expr "(x * 45)" --consts 0,1,45 --prove-all-widths --threads 4
aegis-bv --expr "(x * 315)" --consts 0,1,315 --profile extreme
aegis-bv --expr "(x + x) & 0xFF" --width 512 --profile max --max-ram-mb 2048
aegis-bv --expr "(x ^ y) & 1" --consts 0,1 --lean-db
aegis-bv --sync-lean-db lean_bitvec_db.json
aegis-bv --ll input.ll --arch x86-64
aegis-bv --omega-brain omega_source.ll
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

**Unified knobs (0.5.6, extended 0.5.8)** — the same resource contract
across every entry point (`aegis-bv` CLI, `benchmarks/spec_extract.py`,
composite action):

| knob | where | meaning |
|---|---|---|
| `--profile {eco,balanced,max,extreme}` | everywhere (`AEGIS_PROFILE` env) | sizes threads / RAM cap / node & SMT budgets; never touches the oracles |
| `--max-ram-mb <MB>` | `aegis-bv` | overrides the profile RAM cap (node budget rescaled) |
| `--node-budget <N>` / `--smt-budget <S>` | `aegis-bv` | explicit search budgets (override the profile) |
| `--timeout <S>` | `aegis-bv --scan-file` | per-Lean-call budget (default 900 s) |
| `--jobs N` / `--jobs auto` | `benchmarks/run.py`, `spec_extract` | parallel proof workers (`auto` = CPU count, capped at 8); report order preserved |
| `--cache` / `--no-cache` / `--trust-cache` | `aegis-bv`, `spec_extract` | proof-cache reuse (`trust-cache` re-uses a deliverable without re-certifying Lean — local replay only, never CI) |
| `--functions f1,f2` | `spec_extract` | extract/prove only these functions — targeted iterative runs |
| `--no-dedup` | `spec_extract` | disable identical-block dedup (default on: same prog/consts/arity ⇒ one pipeline pass, result replicated with explicit `dedup` flags — the replicated status is the real proof's status, never invented) |

**SPEC corpus workflow (`benchmarks/spec_extract.py`, 0.5.8)** — measure
honestly which fraction of a real clang-generated `.ll` tree the frontend
covers, then prove every pure block:

```bash
clang -O0 -Xclang -disable-O0-optnone -S -emit-llvm -o k.ll k.c
opt -passes=mem2reg -S -o k.ll k.ll
python3 benchmarks/spec_extract.py . --prove --jobs auto \
        --out-dir spec_out --format csv sarif
# targeted re-run on one function:
python3 benchmarks/spec_extract.py . --prove --functions kernel --json spec_out/r.json
```

The CI runs this end to end on the repo's own C corpus
(`clang-corpus` job): compile with clang → extract → prove with Lean 4.28.0
+ Bitwuzla → re-check the fail-closed invariants (no invented status, no
pipeline EXCEPTION, every rejection with an explicit reason).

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
