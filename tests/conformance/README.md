# o3 conformance suite

Positive tests: `NN_*.o3` + sibling `NN_*.expected` (exact stdout;
`src/main.rs` `cmd_test` compares trimmed stdout, runs both
`--backend vm` and `--backend interp`).

```
o3 test tests/conformance
```

Negative tests: `negative/*.o3` + `negative/*.o3.expected_err`
(one expected diagnostic substring per file). They are **not** run by
`o3 test`; run them with:

```
python tests/check_negative.py
```

> **Known harness issue (integrator, `src/main.rs`):** `collect_o3`
> recurses into sub-directories, so `o3 test tests/conformance` also
> picks up `negative/*.o3` and will report them as failures (they are
> supposed to fail `o3 check`, and `cmd_test` requires success).
> One-line fix outside this lane's ownership: skip a directory named
> `negative` in `collect_o3`. Until then, `check_negative.py` is the
> authoritative runner for the negative tests, and a full-suite run
> will show 2 extra FAIL lines per negative file (vm + interp).

## Syntax pinned by this suite

Written to the language surface in the brief; where the brief was
terse, this suite pins the following (front-end lane: build to this,
or change the tests deliberately):

- No semicolons; `//` comments; `///` doc comments.
- `fn name(a: Int) -> Ret !{io, rand} { ... }` â€” optional `-> Ret`,
  then optional effects. `main` that prints needs `!{io}`.
- `let` / `var`, optional `: Type`; assignment `x = expr` (var only).
- Record types: `type Character { name: Text  health: Int }`
  (newline-separated fields). Record literals:
  `Character { name: "Aria", health: 10 }`;
  spread: `Character { ...base, health: 4 }`.
- Variant types: `type State = Idle | Walking(Int) | Dead`
  (first variant without a leading bar in these files is written on
  its own line after `=`; positional payloads only).
- Variant construction `Walking(3)`, `Some(x)`, `Ok(x)`;
  patterns `Walking(speed)`, `Some(Ok(v))`, literals, `_`.
- Match arms are newline-separated, no commas: `Pat => expr`.
- `if cond { ... } else { ... }` is an expression; bare `if` as a
  statement is allowed. Trailing block expression is the value.
- `for x in xs { ... }`, `while cond { ... }`, `return expr`,
  blocks as statements, shadowing by a second `let` in one scope.
- Pipe `a |> f(x)` / `a |> f` inserts `a` as the first argument.
- Lambdas: `fn(x: Int) -> Int { x * 2 }` (typed params).
- String interpolation: `"${expr}"`. (Choosing `$` deliberately:
  a bare `{expr}` form collides with JSON text such as
  `{"name":...}` in `21_json_decode_record`.)
- Range expression `lo..hi` (exclusive hi) and `range(lo, hi)` /
  `range(hi)` builtins; list/map literals `[1, 2]`, `{ "k": v }`.
- `json.decode<Character>(text)` typed decode must materialise a
  record (the untyped decoder in `value.rs` yields a `Map`).

## Deterministic-dice expectation (26_dice_seeded)

Computed independently from `src/value.rs` with a Python
reimplementation of splitmix64: `rand.seed(7)` sets
`state = 7 ^ 0x853c49e6748fea9b`; three steps of
`next % 6` give raw values `0, 5, 3`; the test prints
`1 + rand.int(6)`, i.e. faces `1, 6, 4`.

Excluded from exact-stdout tests on purpose: `time.now` (wall
clock), `rand.float` (float formatting), `spawn` (scheduling),
`fs.*` (environment), `net.get` (not linked).
