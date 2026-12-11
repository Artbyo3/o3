# o3 Build Status

**Snapshot:** 2026-12-11 (day one) Â· **Owner:** Lane 1 (Architect) maintains this file Â·
**Companions:** `SPEC.md` (language), `DECISIONS.md` (rationale)

All lanes are active from day one. The shared interfaces are already written
and frozen as the integration contract: `src/ast.rs` (AST, diagnostics,
`Program`/`FnDecl`/`TypeDecl` shapes), `src/value.rs` (runtime `Value`,
`BUILTIN_NAMES`, arithmetic, JSON, deterministic `rand`), and `src/main.rs`
(CLI glue: `run`/`build`/`check`/`fmt`/`test`/`bench`/`repl`/`doc`/`mcp`).
Lanes build against those files; they do not edit them. A lane that needs an
interface change requests it via Lane 1, who amends the spec first, then the
interface, then this table. Each lane updates its own row (doing / done /
blocked-on) as work lands; "blocked on" must name a concrete artifact, or say
the shared interfaces are ready.

## Lane table

| Lane | Owns | Doing now | Done | Blocked on |
|---|---|---|---|---|
| Architect | `SPEC.md`, `DECISIONS.md`, `STATUS.md` (Lane 1). Integration contract: `src/ast.rs`, `src/value.rs`, `src/main.rs` interfaces (amendments by request only) | Writing the three owned documents from the brief + `ast.rs`/`value.rs`/`main.rs`/`Cargo.toml` | Interfaces read and taken as authoritative; spec/decision/status structure set | Nothing â€” `ast.rs`/`value.rs` interfaces are written. Other lanes consume this lane's output |
| Frontend | `src/syntax.rs` (lexer, parser, canonical formatter), `src/types.rs` (type + effect checker, `analyze`/`check`) | Implementing lexer/parser/formatter per `SPEC.md` Â§3â€“Â§4, then the checker per Â§5â€“Â§6 | AST consumed; stub modules in place (`parse_program`/`parse_expr`/`format_program`, `analyze`/`check`) | Nothing â€” `ast.rs`/`value.rs` interfaces ready. Needs `SPEC.md` grammar (this snapshot) |
| VM/Runtime | `src/vm.rs` (stack bytecode VM), `src/interp.rs` (reference interpreter). Runtime semantics in shared `src/value.rs` | Implementing interpreter + VM against `SPEC.md` Â§8â€“Â§9, including callback builtins, `?` propagation, deterministic `rand` | CLI glue calls both backends (`o3 run --backend interp\|vm`); `value.rs` runtime complete | Nothing â€” `ast.rs`/`value.rs` interfaces ready. End-to-end runs wait on Frontend parser producing real ASTs |
| Native/Optimizer | `src/native.rs` (typed-Rust transpiler, `build_native`/`generate_rust`, build options) | Implementing the typed-subset transpiler + `rustc -o3 -C target-cpu=native -C lto=fat` build per `SPEC.md` Â§12 and DECISIONS D2/D13 | `main.rs` build command wired (`-o`, `--profile`, `--no-parallel`, `--emit-rust`) | Nothing â€” `ast.rs`/`value.rs` interfaces ready. Typed subset needs Frontend single-file `types::analyze`/`TypeInfo` |
| Stdlib/Examples | `std/*.o3`, `examples/*.o3` (the 20 programs in `SPEC.md` Â§13.1) | Drafting stdlib `.o3` files and the 20 example programs against the spec grammar | Example naming anchored by `examples/01_hello.o3` (README quick-start) | Nothing â€” `ast.rs`/`value.rs` interfaces ready. Programs can only be verified end-to-end once Frontend lands |
| Verification | `tests/conformance/` (`*.o3` + `*.expected`, negative tests), `bench/` (`run_bench.py`, `RESULTS.md`) | Standing up the conformance harness expectations and benchmark plan per `SPEC.md` Â§10.5/Â§13.2 | `o3 test` harness in `main.rs` (both backends, `.expected` comparison); `o3 bench` dispatch in place | Nothing â€” `ast.rs`/`value.rs` interfaces ready. Meaningful runs wait on Frontend + VM/Runtime producing runnable programs |

## Integration order

1. **Interfaces (done):** `ast.rs` + `value.rs` + `main.rs` CLI glue.
2. **Spec (this snapshot):** `SPEC.md`, `DECISIONS.md`, `STATUS.md` (Lane 1).
3. **Frontend:** parser/formatter/checker â€” everything else consumes real ASTs.
4. **VM/Runtime + Stdlib/Examples:** backends and programs against the spec;
   `o3 test` becomes meaningful as soon as the parser lands.
5. **Native/Optimizer:** needs the checker's whole-program `TypeInfo`.
6. **Verification (continuous):** conformance suite grows with each lane's
   landing; benchmarks (`o3 bench` â†’ `bench/RESULTS.md`) run only against
   working native builds, and are the sole source of performance claims
   (DECISIONS D11).

## Rules of the swarm

- **Ownership is exclusive.** Only the owning lane edits its files; Lane 1
  owns only the three Markdown documents and the interface contracts.
- **Interfaces change through Lane 1.** AST/value shape changes require a
  spec amendment first, so no lane builds against a moving target.
- **Semantics disputes are settled by tests.** The conformance suite
  (interpreter â‰¡ VM, Â§10.5) arbitrates disagreements; the spec is then
  amended to match the pinned behavior.
- **No performance claim without `bench/RESULTS.md`.** Marketing language
  stays benchmark-gated (Â§1 of `SPEC.md`).
- Parallel `cargo build` runs by multiple lanes clash; verification builds
  are coordinated by the Verification lane (Lane 1 does not build).

## Final integration snapshot (integrator, end of day one)

All six lanes landed; the integrator merged follow-up fixes across lanes
(optional `=` in type decls, `set_at` primitive + checker/native support,
VM `Error(..)`/`None`/variant-JSON fixes, native fold/spread/lambda/map-order/
insert/set_at/matmul fixes, split-stream fusion, MCP stdout-lock deadlock fix,
exe-relative `std/` import search). Verified on `target/release/o3.exe`:

| Lane | Done | Evidence |
|---|---|---|
| Architect | `SPEC.md`, `DECISIONS.md` (D1â€“D17), this file | Read-back verified |
| Frontend | `src/syntax.rs`, `src/types.rs` complete | Conformance parse/check; formatter fixed-point over 65 repo files |
| VM/Runtime | `src/interp.rs`, `src/vm.rs` complete | 56/56 conformance runs (interp+VM) |
| Native/Optimizer | `src/native.rs` complete (typed subset, documented errors outside it) | 20/20 examples native==VM; 11/11 unit tests; bench checksums match |
| Stdlib/Examples | 10 std files, 20 examples | All check clean; examples identical on 3 backends; imports verified |
| Verification | 28+6 conformance, 7x3 benchmarks, `ACCEPTANCE.md` | 56/56 + 6/6 negative; `bench/RESULTS.md` final run |

**Blocked on: nothing.** Follow-up rounds then closed the remaining gaps:
VM/interp quadratic scaling fixed (ForNext list clone), in-place update fast
paths, hash-indexed insertion-ordered maps, split-stream fusion, interval
analysis with int-specialization (plain arithmetic where proven safe),
benchmark resizing so timing isn't startup-dominated, and a WASM wasip1
backend (`o3 build --wasm`, verified under Node WASI). Final evidence:
conformance 56/56, negatives 6/6, unit tests 21/21, examples 20/20 identical
on interp/VM/native/WASM, and the bench bar **PASS** (geomean 1.86x vs Rust,
win/tie on all 7 â€” see `bench/RESULTS.md` and `ACCEPTANCE.md`). Remaining
documented limitations: interp/VM speed at full benchmark size, C/Go
comparison awaiting those toolchains, instrumented PGO deferred (D13).
