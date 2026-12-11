# o3

A statically-typed, pure-by-default programming language with explicit effects,
whole-program compilation, and native/WASM backends. Performance is measured
publicly in `bench/RESULTS.md`.

> **Note on the GitHub language stats:** this repository contains the o3
> *compiler*, which is implemented in Rust (`cargo build --release` produces
> the `o3` binary — GitHub's ~97% Rust bar reflects that implementation).
> The o3 language itself — standard library, examples, and demo programs —
> lives in `std/`, `examples/`, and `demo/`. This is the same arrangement as
> the Go repository (compiler written in Go) or rustc (written in Rust).

o3 is a statically-typed, pure-by-default language with inferred types, explicit
effects (`!{io}`, `!{rand}`, â€¦), no null, no exceptions, no garbage collector â€”
and whole-program compilation with automatic parallelization, SIMD
vectorization, and data-layout optimization. You write the simple sequential
version; the compiler ships the fast parallel one.

```o3
fn party_power(party: List<Character>) -> Int {
  party
    |> filter(fn(c) { c.health > 0 })
    |> map(fn(c) { c.health * 2 })
    |> sum()
}
```

Written sequentially. Compiled parallel + vectorized. Deterministic.

## Quick start

```sh
cargo build --release
./target/release/o3 run examples/01_hello.o3
./target/release/o3 build bench/o3/numeric_sum.o3   # fastest native binary
./target/release/o3 check myfile.o3 --json          # structured diagnostics for humans + agents
./target/release/o3 fmt myfile.o3                   # canonical form (the formatter is part of the language)
./target/release/o3 test                            # conformance suite (interpreter + VM backends)
./target/release/o3 bench                           # o3 vs Rust vs Python, geomean bar in bench/RESULTS.md
./target/release/o3 repl
./target/release/o3 mcp                             # MCP server for AI agents (o3_check/o3_format/o3_run/o3_symbols)
```

No project file, no config, no dependency step: `o3 run main.o3` just works.

## How it works

- **Purity by default** â€” effects are declared (`fn load(p: Path) -> Result<Config, Error> !{io}`),
  so pure code can be reordered, fused, vectorized and parallelized automatically.
- **Whole-program compilation** â€” every function inlined/specialized with full knowledge; no ABI boundaries.
- **No GC, no borrow-checker fights** â€” ownership with scoped borrows, inferred away. Arenas for bulk allocation.
- **Total functions** â€” no null (use `Option`), no exceptions (use `Result`, handled by exhaustive `match`).
- **One canonical way** â€” the formatter is the language; AI agents write correct o3 first-try or get
  the exact fix from `o3 check --json`.

`o3 run` uses the bytecode VM for instant start; `o3 build` produces the fastest native binary
(o3 â†’ typed Rust â†’ rustc/LLVM `-o3 -C target-cpu=native`, auto-vectorizing) â€” with runtime-checked
parallel pipelines, deterministic reductions, and seeded deterministic `rand`.

See `SPEC.md` for the language, `DECISIONS.md` for design decisions, `STATUS.md` for the
build swarm's live state, and `bench/RESULTS.md` for the numbers.

## Demo applications (`demo/`)

All written in o3 and compiled to native Windows executables (Win32 GUI
builtins â€” no terminal, no HTML):

```sh
o3 build demo/breakout.o3  -o demo/breakout.exe   # Neon Breakout (arcade game)
o3 build demo/spin3d.o3    -o demo/spin3d.exe     # software 3D renderer (torus/cube/pyramid)
o3 build demo/viewer3d.o3  -o demo/viewer3d.exe   # 3D model inspector (.obj loader/renderer/exporter)
o3 build demo/adventure_term.o3 -o demo/adventure_term.exe  # interactive console adventure
o3 run   demo/adventure.o3                       # HTML-generating battle viewer demo
```

Sample 3D models live in `demo/models/` (regenerate with
`python demo/tools/make_models.py`).
