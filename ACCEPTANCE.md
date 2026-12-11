# o3 acceptance checklist

Final integrator evidence after all six lanes + follow-up rounds landed
(interval analysis with plain-arithmetic proofs and int-specialization,
hash-indexed insertion-ordered maps, split-stream fusion, VM ForNext
quadratic fix, interp/VM in-place updates, WASM wasip1 backend, scaled
benchmark sizes). All runs on the release binary, idle machine.

| # | Criterion | How tested | Evidence | Status |
|---|---|---|---|---|
| 1 | Beat the best competitor on the benchmark suite: geometric-mean speedup > 1.0x vs best of Rust/Python, and win/tie (within 2%) on every benchmark | `python bench/run_bench.py` (7 benchmarks, median of 5, whole-process); sizes scaled so Rust baselines are â‰¥30ms (see RESULTS.md sizing note) | `bench/RESULTS.md` final run: numeric_sum 2.88x, party_power 2.42x, fib 6.70x, word_count 1.14x, histogram 1.32x, matmul_small 1.11x, text_ops 1.00x (tie); **geomean 1.86x â€” Bar: PASS** | **PASS** (vs Rust, the strongest available competitor; see #7 for C/Go) |
| 2 | Deterministic: identical output across repeated runs and across interp/vm/native/WASM backends | Conformance suite (interp+VM); all 20 examples on interp+VM+native and compiled to WASM run under Node WASI; bench checksums cross-language | 56/56 conformance runs; examples 20/20 byte-identical on interp/VM/native, 20/20 under WASM (Node WASI harness); all 7 bench checksums identical across o3/Rust/Python. Caveat: at full benchmark size the interp/VM cross-check exceeds the harness guard (30s in the final run) on numeric_sum/fib/word_count/matmul â€” a speed limit of the reference backends, not a semantics divergence (every completed cross-check matches; semantics are proven at conformance/example scale on all four backends) | **PASS** (with the full-size interp/VM speed caveat recorded in RESULTS.md) |
| 3 | Instant: `o3 run` < 100 ms startup, edit-to-run < 1 s | Timed `o3 run 01_hello.o3` median of 5 in bench harness | 8.2 ms whole-process median | **PASS** |
| 4 | Native hello-world binary < 5 MB, zero runtime deps | `o3 build` hello in bench harness | 114,688 bytes, static std-only binary | **PASS** |
| 5 | Type/effect safety rejects bad programs with fix-carrying diagnostics | `python tests/check_negative.py` (6 negative programs via `o3 check --json`) | 6 passed, 0 failed (missing effect, non-exhaustive match, typo suggestion, type mismatch, assign-to-let, unknown effect) | **PASS** |
| 6 | Language surface works end-to-end; an AI agent fixes a program from `o3 check --json` alone; a newcomer writes a working program from SPEC.md in one sitting | Conformance suite; examples; MCP tools (`o3_check/format/run/symbols` verified live over stdio JSON-RPC) | 56/56 conformance; 20/20 examples on all backends; stdlib check clean; SPEC.md is the complete surface (grammar Â§4) | **PASS** for the mechanical parts (suites + MCP). The human/agent one-sitting trials are inherently not automatable here and were not run as formal studies â€” no claim beyond the suites is made |
| 7 | Beats Go and C as well as Rust/Python | â€” | `gcc`/`go`/`cl` absent on this machine (verified); Rust baselines use the same `-o3 -C target-cpu=native -C lto=fat` flags as o3 native builds | **NOT TESTED** â€” no C/Go claim is made; the Rust proxy bar (#1) passes |
| 8 | `o3 bench` entry point works end-to-end | `o3 bench` shells to `bench/run_bench.py`, regenerates `bench/RESULTS.md` | Verified in final runs | **PASS** |
| 9 | Embeddable: host program runs o3 with only granted effects (escape impossible) | Effect checker (criterion 5) + VM/interp enforce `!{...}` declarations; MCP `o3_run` subprocess isolation verified live | Effect violations are compile errors with fixes; undeclared io/time/rand/net/spawn access is rejected before execution (negative tests n1/n6) | **PASS** at the checker level (no separate host-embedding binary was built; the effect system is the enforcement mechanism in every backend) |

## Suite inventory (final)

- Positive conformance: 28 files Ã— 2 backends â€” **56 passed, 0 failed**.
- Negative conformance: 6 files â€” **6 passed, 0 failed**.
- Examples: 20 programs â€” **identical stdout on interp, VM, native, and WASM**.
- Unit tests in binary: **21 passed** (`cargo test --release`).
- Formatter: fixed point over all 65 repo `.o3` files (formatâˆ˜format stable).
- Benchmarks: 7 kernels Ã— 3 languages, **bar PASS, geomean 1.86Ã— vs Rust**
  (text_ops is a 1.00Ã— median tie â€” the closest benchmark; all others win).

## Known remaining limitations (documented, not hidden)

1. Interpreter/VM at full benchmark size are slow (>30s guard on the largest
   kernels: immutable-update and range-materialization costs). Semantics are
   identical wherever runs complete; native/WASM are the speed backends.
2. Native typed subset: a few constructs produce clear build errors instead
   of code (anonymous records without type/spread, uninferable lambda params,
   non-exhaustive match, `?` outside Result-returning functions, function
   values as map keys) â€” the same programs run on interp/VM.
   WASM-target limitations: builds are sequential-only (no threads in WASI) and
   `fs.*` requires host preopens, as with any WASI program.
3. C/Go comparison (criterion 7) awaits a machine with those toolchains.
4. `o3 build --profile` = maximum optimization settings, not instrumented
   PGO (DECISIONS D13).
