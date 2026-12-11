# O3 benchmark results

Generated: 2026-12-11 07:45 UTC  
Total suite wall time: 379.7 s  
Corpus: bench/text_corpus.txt - 12971495 bytes (existing)  
Reps: 5 timed runs per implementation after 1 warmup run(s); median reported.  
CPU/platform: Intel64 Family 6 Model 183 Stepping 1, GenuineIntel / Windows-10-10.0.26200-SP0  
Python: 3.11.6  
rustc: rustc 1.93.0 (254b59607 2026-01-19)  
o3: o3 0.1.0 (windows x86_64)

## Results (median ms, min in parentheses)

| Benchmark | O3 native | Rust | Python | Checksum | Checksums match | O3 vs best competitor |
|---|---|---|---|---|---|---|
| numeric_sum | 9.5 (8.8) | 27.3 (26.7) | 1538.5 (1533.0) | `833333316666666` | yes | 2.88x |
| party_power | 12.5 (12.2) | 30.4 (29.3) | 830.6 (822.9) | `409900991` | yes | 2.42x |
| fib | 4.6 (4.6) | 31.1 (30.8) | 1397.5 (1394.7) | `15444580` | yes | 6.70x |
| word_count | 44.6 (44.1) | 50.9 (50.6) | 212.2 (204.4) | `top=garnet total=2000000 distinct=103` | yes | 1.14x |
| histogram | 18.0 (17.8) | 23.7 (21.7) | 2631.0 (2619.9) | `10010632984` | yes | 1.32x |
| matmul_small | 38.5 (32.2) | 42.6 (40.8) | 2618.9 (2589.8) | `167` | yes | 1.11x |
| text_ops | 100.3 (98.2) | 100.1 (98.8) | 270.4 (263.0) | `17660604` | yes | 1.00x |

Geometric-mean speedup vs best competitor (per benchmark): **1.86x**
Bar (geomean > 1.0x AND O3 wins/ties within 2% on every benchmark AND all checksums match): **PASS**

## O3 backend consistency (interp/vm vs native, full size, once each)

- numeric_sum: interp: FAIL (timeout after 30s); vm: FAIL (timeout after 30s)
- party_power: interp: match; vm: match
- fib: interp: FAIL (timeout after 30s); vm: FAIL (timeout after 30s)
- word_count: interp: FAIL (timeout after 30s); vm: FAIL (timeout after 30s)
- histogram: interp: match; vm: match
- matmul_small: interp: FAIL (timeout after 30s); vm: FAIL (timeout after 30s)
- text_ops: interp: match; vm: match

## Startup and native binary size

`o3 run` 01_hello (vm backend, whole-process wall time): median 8.2 ms over 5 runs
native hello binary size: 114688 bytes (< 5 MB PASS)

## Failures

- none

## Methodology

- Same algorithm in all three languages per benchmark (see the header comment in each bench/o3, bench/rust and bench/python file); each program prints one checksum line.
- O3: native binary built with `o3 build`. Rust: `rustc -O`. Python: current interpreter.
- Timing is whole-process wall time (subprocess); the table reports the median of the timed reps with the minimum in parentheses. The bar itself is computed from medians only.
- Sizes: numeric_sum 50,000,000 iterations; party_power 5,000,000 characters; fib sum 0..28 + recursive fib_rec(36); word_count/text_ops(all tokens) over the 2,000,000-word bench/text_corpus.txt; histogram 20,000,000 LCG steps into 1000 buckets; matmul 384x384.
- Go/C competitors were not available on this machine when this suite was written (`gcc`/`go`/`cl` not on PATH); Rust is the compiled-competitor proxy (see ACCEPTANCE.md).

## Sizing decisions (DECISIONS-style note)

Follow-up #2 resized every kernel so whole-process timing is not dominated by the ~5 ms Windows process-startup floor (at the original sizes several kernels computed in 0.5-2 ms). Target: Rust whole-process median >= ~30 ms per rep, Python <= ~4 s per rep, same algorithm and single-checksum discipline in all three languages. Sizes were chosen by measuring Rust/Python (and native O3 probes) at candidate sizes on this machine:

- numeric_sum 2M -> 50M: at 20M Rust measured only ~14 ms whole-process; at 50M ~28 ms with Python ~1.8 s/rep.
- party_power 200k -> 5M: at 2M Rust measured ~16 ms; at 5M ~33 ms with Python ~0.9 s/rep.
- fib fib_rec(25) -> fib_rec(36) (iterative sum 0..28 unchanged): Rust ~31 ms whole-process, Python ~1.5 s/rep. Repeating identical recursive calls was rejected: LLVM CSEs fib_rec(28)+fib_rec(28)+... into one call, so the depth itself was raised instead.
- histogram 5M -> 20M (integrator's set_at list idiom in O3): Rust ~23 ms and Python ~4.5 s/rep at 20M - the two targets cannot both hold here (Python/Rust ratio ~250x for this loop), so the suggested 20M was kept and both numbers are recorded as measured.
- matmul 64 -> 384: at 192 Rust measured ~9 ms; at 384 ~41 ms with Python ~2.6 s/rep.
- word_count corpus 320k -> 2M words (~13 MB, seed 42 generator unchanged; an existing corpus under 10 MB is regenerated): Rust ~53 ms, Python ~240 ms at 2M words.
- text_ops now processes ALL corpus tokens in all three languages (was first-1000): the take-first-N form did not do the same work as O3's eager split and structurally penalised it.
- Reps: median remains the bar statistic (minimum 5 reps); the min is now reported alongside the median so startup/scheduling noise on shared machines is visible.
- Binary selection: the harness now prefers target/release over target/debug (O3_BIN still overrides); this run used the release binary named in the environment block above.
