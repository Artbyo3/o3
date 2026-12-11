# o3 Design Decisions

**Date:** 2026-12-11 Â· **Owner:** Lane 1 (Architect) Â· **Companion:** `SPEC.md`

Entries D1â€“D14 are the frozen initial decisions of v1, recorded at kickoff
before the lanes began building. Entries are immutable once written: a later
change is a new entry (D15+) that supersedes the old one by number, and the
old entry stays in the log with its original reasoning intact. Each entry is
explained in two to four sentences: what was decided, why, and the consequence
implementers must live with.

## D1. Single Rust crate with logical modules

The implementation is one Cargo crate (`Cargo.toml`, lib-free binary `o3`)
with logical modules â€” `syntax`, `types`, `interp`, `vm`, `native`, `value`,
`ast` â€” instead of six separate crates. This keeps builds fast and dependency
interaction trivial while the swarm is moving, and the shared interfaces in
`ast.rs`/`value.rs` already define the seams a later split would cut along.
If the project outgrows one crate, modules can be promoted to crates without
changing any interface.

## D2. Native backend transpiles o3 to typed Rust and invokes rustc

`o3 build` transpiles o3 to typed Rust and compiles it by invoking
`rustc -o3 -C target-cpu=native -C lto=fat`, rather than emitting Cranelift
IR directly. LLVM gives us its auto-vectorizer and optimizer for free, which
Cranelift (no auto-vectorizer) cannot match, and reusing `rustc` keeps the
native toolchain surface to one well-tested compiler. The typed subset is
covered in v1 only: an unsupported construct is a clear build error naming
the construct, and the same program still runs correctly on the VM.

## D3. No external crates

The CLI, JSON parsing/encoding, and the MCP server are hand-rolled in-tree,
with no `serde`, `clap`, or any other dependency: `cargo build` is
dependency-free and the resulting binary stays small and auditable.
Hand-rolled code must nonetheless meet the JSON contracts in `SPEC.md`
exactly, because agents consume `o3 check --json` and MCP output
mechanically. External crates may be reconsidered only by a superseding
decision that justifies the build and size cost.

## D4. Closures capture the environment by value snapshot

A closure copies its defining environment at creation time, so capture is a
deterministic, documented snapshot rather than a reference to live bindings.
A `var` mutated after capture is therefore not visible inside the closure,
and captured bindings are immutable inside the closure body. This costs some
copying in the VM/interpreter and buys total determinism for parallelization
and for identical behavior across all backends.

## D5. `for x in xs { â€¦ }` loops; assignment is a statement for `var` only

Iteration uses the single form `for x in xs { â€¦ }` over lists and ranges, and
mutation uses the assignment statement `x = expr`, which is legal only when
`x` is a `var` binding. There is no field assignment, no index assignment,
and no `break`/`continue` in v1, because the AST has no nodes for them and
the surface should stay exactly as small as the semantics we can test. Users
update data functionally (`push`, `insert`, record spread) and exit loops by
condition or `return`.

## D6. String-path imports with whole-program merge

Imports are written `import "std/list"` and resolved relative to the
importing file first, then the `std/` tree, exactly in the candidate order
implemented in `main.rs`. Imported declarations are merged whole-program
into one global namespace, with each canonical file included once, so every
dependency exists in exactly one version and forward references just work.
There is no module namespacing and no version resolution in v1; a name
collision across the merged program is a compile error.

## D7. `o3 check --json` prints `{"ok":bool,"diagnostics":[â€¦]}`

Machine-readable checking has one stable contract: `o3 check --json` prints
a single JSON object with `ok` (true iff no error-severity diagnostic) and a
`diagnostics` array of the structured objects defined in `SPEC.md` Â§10.7.
Parse errors, import failures, and even unreadable files are reported in
this same shape in JSON mode, never as prose, so AI agents and editors need
exactly one parser for every failure mode. Human-readable rendering is a
separate, lossy view of the same data.

## D8. Float printing: integral floats print with `.1`

An integral float whose magnitude is below `1e15` prints with one decimal
place (for example `3.0`), and all other floats use Rust's deterministic
shortest-round-trip formatting. This makes the `Float`/`Int` distinction
visible in output instead of silently collapsing `3.0` to `3`, which matters
for a teaching-first language. The rule is identical in `print`, in
containers, in interpolation, and in JSON encoding so output never depends
on which path rendered it.

## D9. `rand` is seeded deterministically per process (SplitMix64)

The PRNG is SplitMix64 with a fixed per-process seed, and `rand.seed(n)`
reseeds it, so a seeded program produces a bit-identical stream on every
run and on every backend (interpreter, VM, and native must all reproduce
the exact sequence). OS entropy is deliberately never mixed in, because
nondeterministic randomness would make conformance tests and benchmarks
unreproducible. Programs that need varying randomness across runs must seed
from `time.now` explicitly, under the `time` effect.

## D10. `spawn` executes deterministically (synchronously, in order) in v1

In v1 a `spawn` task runs to completion at the spawn point, in program
order, and returns an `Int` task id, rather than running concurrently. The
message-passing task API is the interface we commit to, and synchronous
execution is an implementation choice behind it that preserves total
determinism (D9) while the runtime is young. Portable programs therefore
must not depend on concurrency or timing, and a future asynchronous
implementation must remain observationally compatible for conforming
programs.

## D11. Benchmarks compare o3 vs Rust vs Python only

v1 benchmarks measure o3 against Rust and Python baselines only, because no
Go or GCC toolchain is installed on this machine to produce honest C or Go
numbers. The Rust baseline is compiled with the same
`-o3 -C target-cpu=native -C lto=fat` flags as o3's native builds, making it
the strongest available proxy for the compiled-language comparison. This limitation
is stated in the spec pitch and in `bench/RESULTS.md` rather than papered
over: no C or Go comparison is claimed until a toolchain exists to measure
it.

## D12. `print()` adds a newline; runnable files need `main`; REPL is interactive

`print(x)` writes `display(x)` followed by a newline (and `print()` writes
just the newline), and a runnable file must define `main`, whose return
value `o3 run` discards. The REPL evaluates expressions and statements
interactively in a persistent environment and program, suppressing `Unit`
results, so it serves both as a calculator and as a definition scratchpad.
These are small ergonomic contracts, but they are contracts: conformance
tests pin them exactly as written here.

## D13. The v1 PGO flag means maximum optimization settings, not instrumentation

`o3 build --profile` in v1 selects opt-level 3, fat LTO, and
`target-cpu=native` â€” the maximum optimization settings â€” and nothing more.
True profile-guided optimization (instrumented run, collect profile data,
rebuild) is deferred to a later version because it needs a two-pass build
and runtime plumbing that v1 does not have yet. When that lands it will be
logged as a new decision and `--profile` will gain the instrumentation pass
honestly, rather than pretending today's flag already does PGO.

## D14. The VM is a stack bytecode VM whose calls recurse in Rust

The VM executes stack bytecode with a frame per call consisting of an
environment plus a value stack, and a call is implemented by recursing in
the host Rust code rather than by an explicit VM-managed call stack. This
keeps the VM small and fast enough for instant-start `o3 run`, at the
documented cost that o3 recursion depth is bounded by the host stack in v1.
Semantics are not defined by the VM alone: the conformance suite is shared
with the interpreter, and any divergence between them is a bug in a backend,
never a language feature.

## D15. `set_at(list, index, value)` is the indexed-update primitive (integration addition)

Immutable languages still need indexed updates (histograms, simulations), and
"build a new list with one element changed" had no primitive in v1 â€” the
workaround (Map-as-array) was both slow and unidiomatic. `set_at` returns a
new list with one element replaced (bounds-checked, runtime error otherwise);
it is not index assignment syntax (D5 stands). The interpreter and VM
implement it through the shared primitive table, and the native backend
mutates in place when the result is assigned back to the same `var`, which
is semantics-identical because the old list is unreachable afterwards.

## D16. The formatter rewrites `//` comments away; `///` docs are preserved

The AST carries doc comments (`///`) but has no node for free `//` comments,
so `o3 fmt` drops non-doc comments rather than pretending to preserve them.
Formatting is still a byte-stable fixed point (verified over every `.o3`
file in the repo), and `///` documentation â€” the comments that become API
docs via `o3 doc` â€” survives verbatim. Preserving `//` comments through the
AST is future work; until then, put anything that must survive formatting in
a `///` doc comment.

## D17. Leniencies accepted at parse time, canonicalized by the formatter

Three surface leniencies are accepted on input and rewritten to one canonical
form by `o3 fmt`: string interpolation may be written `{expr}` or `${expr}`
(canonical: `{expr}`; a brace group that does not parse as an expression â€”
e.g. JSON text inside a string â€” is literal text); the `=` in `type Name = â€¦`
is optional (canonical: present, per the brief); record type fields and match
arms may omit commas (canonical: commas). Accepting these costs nothing in
semantics and removes three classes of first-try failures for humans and AI
agents, which is the ease criterion that matters (SPEC Â§1).

## D18. WASM backend is wasip1 via the same Rust transpilation, sequential-only

`o3 build --wasm` compiles the same generated Rust to a WASM command module
(`rustc --target wasm32-wasip1`, opt-level 3, fat LTO, panic=abort; no
`target-cpu=native`). WASI has no thread spawning, so WASM builds force the
sequential codegen paths (parallel pipeline helpers are never emitted);
`fs.*` works through host preopens and `print` through stdout, exactly like
any WASI program. All 20 examples produce byte-identical stdout under Node's
WASI harness versus the VM, which is how the four-backend determinism
criterion is verified. A reactor-style embeddable module ABI is future work.

## D19. Overflow checks are elided only where interval analysis proves safety

Checked `Int` arithmetic is a semantic promise (overflow is a runtime error,
never wrapping). The native backend therefore keeps checked operations by
default and emits plain ops only where a whole-program interval analysis â€”
param/return summaries, loop fixpoints with trip bounds, list-element and
length intervals, and constant-interval specialization clones for recursive
functions â€” proves the result fits in `i64`. Anything unproven stays checked;
`Int::MAX + 1` still panics with the o3 message (unit-tested). This is what
lets recursive and loop kernels match hand-written Rust speed (the checks
otherwise block LLVM's optimizations) without giving up totality.

## D20. `read_line() -> Text` is a primitive `io` builtin (interactive programs)

Interactive console programs need stdin, which v1 originally lacked (the HTML
demo worked around it). `read_line()` reads one line, trims the trailing
newline, and returns `""` at EOF; it requires `!{io}` like `print`. It is
implemented identically in the shared runtime (interp/VM) and in native/WASM
codegen (lock-per-call, shared std buffer, CRLF trimmed), enabling genuinely
interactive native applications such as `demo/adventure_term.o3`.

## D21. GUI builtins are native-Win32 only, with inert interp/VM stubs

`gui_open/begin/end/rect/circle/text/key/mouse/delay/close/should_close`
(open a window, pump messages and clear in `gui_begin`, BitBlt-present in
`gui_end`, double-buffered GDI drawing, `GetAsyncKeyState`/`GetCursorPos`
polling; colors are `0xRRGGBB` ints) are implemented in the generated Rust
preamble via direct Win32 FFI with no external crates, `cfg`-gated so
WASM/non-Windows builds get stubs. The interpreter and VM return inert
defaults (`gui_open=false`, `gui_begin=false`), so GUI programs degrade
gracefully under `o3 run` with an explanatory message instead of hanging:
real windows require `o3 build`. All GUI builtins need the `io` effect.
`demo/breakout.o3` (Neon Breakout) is the reference application.

## D22. `sin`/`cos` and `gui_tri`/`gui_line` complete the math + drawing surface

`sin`/`cos` (radians, Int arguments promoted) join `sqrt`/`floor`/`ceil`/
`round` as pure math builtins, identical across interp/VM/native/WASM.
`gui_tri` (filled polygon via GDI `Polygon` with a null pen) and `gui_line`
(`MoveToEx`/`LineTo` with a 1px pen) extend the GUI surface from
rects/circles to arbitrary filled triangles and strokes, which is what makes
a general software 3D renderer expressible in o3 itself
(`demo/spin3d.o3`: parametric torus/cube/pyramid, perspective projection,
normal-based flat shading, painter sorting, orbit camera).

