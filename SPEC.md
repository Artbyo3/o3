# o3 Language Specification

**Version:** 1.0 (for o3 0.1.0) Â· **Date:** 2026-12-11 Â· **Status:** normative for v1
**Source files:** `.o3`, UTF-8 Â· **Authority:** derived from `src/ast.rs`, `src/value.rs`,
`src/main.rs`, and `Cargo.toml`. Where this document and those files disagree, the
files win and this document must be fixed (Lane 1 owns both this spec and the fix).

---

## 1. Pitch and claims discipline

> **A statically typed, pure-by-default language: simple sequential code, compiled with whole-program optimization.**

o3 is a statically typed, pure-by-default language with inferred types inside
function bodies, explicit effects, no `null`, no exceptions, and no garbage
collector. Programs are written as simple sequential code; the compiler ships
the fast parallel/vectorized version.

Claims discipline (normative for all project communication):

- Performance claims are **benchmark-gated**: a speed claim may only be made
  for a workload that appears in `bench/RESULTS.md` with measured numbers.
- v1 benchmarks compare o3 against **Rust and Python only** (see DECISIONS D11):
  no Go/GCC toolchain exists on the development machine, so no C or Go
  comparison is made in v1; Rust is the compiled-language baseline in the suite.
- The gate is the geomean across the benchmark suite in `bench/RESULTS.md`
  (methodology in Â§13.2). Individual regressions are reported, never hidden.
- Ease claims are gated by the conformance/example suite: every construct in
  this spec must be exercised by tests (`o3 test`) or examples (Â§13).

```o3
fn party_power(party: List<Character>) -> Int {
  party
    |> filter(fn(c) { c.health > 0 })
    |> map(fn(c) { c.health * 2 })
    |> sum()
}
```

Written sequentially. Compiled parallel + vectorized. Deterministic.

## 2. Design rules

1. **Data-first.** Programs transform immutable data. There are no classes, no
   inheritance, no in-place mutation operations on values (Â§7). Records and
   variants are the user-defined data types.
2. **No null, no exceptions.** Absence is `Option<T>` (`Some`/`None`); failure
   is `Result<T, E>` (`Ok`/`Err`). Neither ever raises. Uncatchable runtime
   failures (Â§8.1) are a separate, fatal channel and are never a substitute
   for `Result`.
3. **Explicit effects.** Every function either is pure (declares nothing) or
   declares its effects: `!{io}`, `!{time}`, `!{rand}`, `!{net}`, `!{spawn}`
   (Â§6). Pure code may be reordered, fused, vectorized, and parallelized by
   the compiler; effectful code may not be silently reordered.
4. **Immutability by default, opt-in `var`.** `let` bindings cannot be
   reassigned. `var` bindings can, via an assignment statement only.
5. **Ownership and scoped borrows are inferred away.** There is no ownership
   or lifetime syntax and no borrow-checker surface in the language. The
   native compiler generates owned values and scoped borrows internally (Â§12).
6. **Types inferred inside bodies, annotated at boundaries.** Local `let`
   bindings need no annotation when the type is inferable. Named function
   parameters and return types are annotated at the signature boundary;
   lambda parameters may be inferred from context (Â§5).
7. **Errors are structured JSON data.** Compiler diagnostics are JSON objects
   (`o3 check --json`, Â§10), and language-level errors are `Result` values
   that programs encode with `json_encode`. Text scraping of error output is
   never part of any interface. Machine consumers parse JSON; humans get the
   same diagnostics rendered with source lines, carets, and fixes.
8. **The formatter is part of the language.** There is one canonical form.
   `o3 fmt` produces it; `o3 fmt --check` rejects anything else. Two programs
   that differ only in layout are the same program.

There is no project file, no configuration, and no dependency-install step in
v1: `o3 run main.o3` just works (Â§4, Â§10).

## 3. Lexical structure

### 3.1 Files and comments

- A source file is UTF-8 text, conventionally named `*.o3`.
- `//` starts a line comment that runs to end of line.
- `///` starts a **doc comment**. Consecutive `///` lines immediately above a
  `type` or `fn` declaration attach to that declaration (stored as its `doc`
  text, used by `o3 doc`). The marker and one following space are stripped;
  remaining lines are joined with newlines.
- Block comments (`/* â€¦ */`) are **not** in v1; `/*` lexes as `/` then `*`.
- Whitespace (including newlines) is insignificant outside strings and
  comments. Source may span lines freely (multi-line pipelines are normal);
  the formatter canonicalizes layout (Â§2, rule 8).

### 3.2 Tokens

Identifiers: `[A-Za-z_][A-Za-z0-9_]*`. Type names are conventionally
capitalized but capitalization is not enforced by the grammar.

Reserved words (never usable as identifiers):

```
fn let var type match if else for in while return spawn import true false
```

`true`/`false` are Bool literals. Effect names (`io`, `time`, `rand`, `net`,
`spawn`) are contextual identifiers inside `!{â€¦}` only.

Integer literals are decimal digits (single `_` separators between digits are
allowed and ignored) and must fit in `i64`; `-9223372036854775808` is written
with unary minus over the magnitude `9223372036854775808` and is the one
literal whose magnitude may reach `2^63`. An out-of-range integer literal is a
compile-time diagnostic.

Float literals: `DIGIT+ '.' DIGIT+ [exp]` or `DIGIT+ exp`, where
`exp = [eE] [+-]? DIGIT+`. Lexing rule: a `.` begins a float fraction only if
a digit follows it; `1..10` lexes as `1`, `..`, `10` (a range), never as a
float.

Text literals are double-quoted `"â€¦"`. Escapes: `\"`, `\\`, `\n`, `\t`, `\r`,
and `\uXXXX` (four hex digits). Any other escape is a diagnostic. A text
literal containing interpolation holes `{expr}` is an *interpolated* text
(Â§4.6). Unterminated strings are a diagnostic.

Operators and punctuation:

```
+  -  *  /  %        == != < <= > >=      &&  ||
!  .. |> => -> = : , . ( ) [ ] { } < >
```

There are **no semicolons**. `;` is an invalid character and produces a
diagnostic whose fix is "remove the semicolon; o3 statements have no
terminators".

### 3.3 Operator precedence (loosest to tightest)

| Level | Operators | Associativity |
|---|---|---|
| 1 | `\|>` (pipe) | left |
| 2 | `\|\|` | left |
| 3 | `&&` | left |
| 4 | `==  !=  <  <=  >  >=` | non-associative (chaining is an error) |
| 5 | `..` (range) | non-associative |
| 6 | `+  -` | left |
| 7 | `*  /  %` | left |
| 8 | unary `-`, `!` | right |
| 9 | call `(â€¦)`, index `[â€¦]`, field `.name`, try `?` | left (postfix) |

Assignment (`x = e`) is a **statement**, not an expression, and never appears
inside an expression. The `!` of a logical-not is disambiguated from the
`!{â€¦}` effect set by context: effects appear only in signatures (Â§4.3).

## 4. Grammar

Notation: `[ x ]` optional, `{ x }` repetition, `"x"` literal token,
`IDENT`/`INT`/`FLOAT`/`TEXT` lexical classes (`TEXT_LIT` is a text literal,
with optional interpolation holes per Â§4.6; plain `TEXT` never has holes).
`block` is defined in Â§4.4 and
used wherever a braced body is expected.

### 4.1 Program and imports

```ebnf
program     := item* EOF
item        := import | type_decl | fn_decl
import      := "import" TEXT            (* plain text only, no interpolation *)
```

Imports are string paths, e.g. `import "std/list"`. Resolution, merging,
deduplication, and the single global namespace are specified in Â§4.8 and
DECISIONS D6. The formatter emits imports first, in encounter order.

### 4.2 Type declarations

```ebnf
type_decl   := [doc] "type" IDENT type_body
type_body   := "{" record_fields "}"          (* record *)
             | "{" variant_list "}"           (* variant *)
record_fields := (IDENT ":" type ("," IDENT ":" type)* ","?)?
variant_list  := variant ("," variant)* ","?
variant       := IDENT [ "(" payload ")" ]
payload       := field ("," field)*
field         := IDENT ":" type        (* named payload *)
               | type                   (* positional payload *)
type          := IDENT [ "<" type_list ">" ]
               | "fn" "(" [type_list] ")" "->" type
               | "(" type ")"
type_list     := type ("," type)*
```

A body is a record when its first item is `IDENT ":"` (or the body is empty,
`type Unit2 {}` â€” a field-less record). Otherwise it is a variant list. Each
variant's payload is written either all-named or all-positional; mixing the
two forms **within one variant** is a diagnostic. Named-payload fields are
accessible by name (Â§5.4); positional payloads are destructured positionally.

User types take **no type parameters** in v1 (`TypeDecl` has none). Generic
types are the builtins of Â§5.1 only.

### 4.3 Functions, lambdas, and effects

```ebnf
fn_decl    := [doc] "fn" IDENT "(" params ")" ["->" type] [effects] block
params     := (IDENT ":" type ("," IDENT ":" type)* ","?)?
lambda     := "fn" "(" lambda_params ")" [effects] block
lambda_params := (IDENT [":" type] ("," IDENT [":" type])* ","?)?
effects    := "!{" [effect ("," effect)*] "}"
effect     := "io" | "time" | "rand" | "net" | "spawn"
```

- A named `fn` declaration is distinguished from a lambda by the identifier
  after `fn`. Lambdas have no return-type annotation in the grammar (the
  return type is inferred) but parameters and effects may be annotated.
- An omitted effect set means **pure**. `!{}` is exactly pure.
- The block is the body; its value (tail expression or `Unit`, Â§4.4) is the
  return value when the return annotation is omitted or `Unit`.

### 4.4 Blocks, statements, and bindings

```ebnf
block     := "{" stmt* [expr] "}"
stmt      := let_stmt | var_stmt | assign_stmt | expr
let_stmt  := "let" IDENT [":" type] "=" expr
var_stmt  := "var" IDENT [":" type] "=" expr
assign_stmt := IDENT "=" expr
```

- A block's value is its trailing expression if present, else `Unit`.
  A block used as a statement discards its value.
- `let` creates an immutable binding; `var` a mutable one. Each may carry a
  type annotation; unannotated bindings are inferred (Â§5.5).
- Assignment is a statement of the exact form `x = expr` and targets a plain
  identifier only â€” there is no field or index assignment in v1 (Â§7).
  Targets must be `var` bindings (Â§8.3); assigning a `let`, a parameter, a
  loop variable, or a captured binding is a compile-time error.
- Statement/expression boundaries are grammatical, not newline-based: a
  statement ends where the next token cannot continue the expression. The
  formatter puts one statement per line in canonical form.

### 4.5 Expressions

```ebnf
expr        := pipe_expr
pipe_expr   := logic_or ("|>" logic_or)*          (* Â§4.7 *)
logic_or    := logic_and ("||" logic_and)*
logic_and   := comparison ("&&" comparison)*
comparison  := range_expr (( "==" | "!=" | "<" | "<=" | ">" | ">=" ) range_expr)?
range_expr  := additive [".." additive]
additive    := multiplicative (("+" | "-") multiplicative)*
multiplicative := unary (("*" | "/" | "%") unary)*
unary       := ("-" | "!") unary | postfix
postfix     := primary ( call_suffix | index_suffix | field_suffix | "?" )*
call_suffix := [type_args] "(" [args] ")"
type_args   := "<" type_list ">"
args        := arg ("," arg)* ","?
arg         := [IDENT ":"] expr                   (* named or positional *)
index_suffix:= "[" expr "]"
field_suffix:= "." IDENT
primary     := INT | FLOAT | "true" | "false" | TEXT_LIT
             | IDENT | "(" expr ")" | lambda
             | list_lit | map_lit | record_lit
             | block | if_expr | match_expr
             | for_expr | while_expr
             | "return" expr | "spawn" expr
list_lit    := "[" [expr ("," expr)* ","?] "]"
map_lit     := "{" [expr ":" expr ("," expr ":" expr)* ","?] "}"
record_lit  := [IDENT] "{" [rec_field ("," rec_field)* ","?] "}"
rec_field   := IDENT ":" expr | ".." expr          (* spread, at most one *)
if_expr     := "if" expr block ["else" (block | if_expr)]
for_expr    := "for" IDENT "in" expr block
while_expr  := "while" expr block
match_expr  := "match" expr "{" arm (","? arm)* ","? "}"
arm         := pattern "=>" expr                  (* expr may be a block *)
```

Notes on the grammar:

- **Map vs. block braces.** Where the grammar expects a block (after a
  signature, `if`/`else`, `for`, `while`, a lambda, or a match arm), braces
  are a block. In operand position, `{` begins a map literal when it contains
  a top-level `expr :` pair; a brace group that starts a statement is a
  block. `{}` in operand position is the empty map.
- **Calls** apply to any postfix expression: named functions, lambdas
  (`fn(x) { x + 1 }(2)`, parenthesize when needed for clarity), closure
  variables, record fields holding functions, and variant constructors with
  positional payloads (`Some(1)`, `Err(Error("boom"))`).
- **Named arguments** are written `name: expr` and bind by parameter name.
  Positional arguments fill the remaining parameters in order. Binding the
  same parameter twice is an error.
- **Explicit type arguments** (`f<Int>(xs)`, `map<Int, Text>(xs, f)`) are
  accepted and checked against the callee's signature; user functions are
  non-generic in v1, so type arguments on them must match their declared
  parameter types.
- **Loops have no `break`/`continue`** in v1 (there is no such node in the
  AST). Exit a loop by its condition/iterator or by `return` from the
  enclosing function.
- **`return expr`** exits the enclosing named function â€” or the enclosing
  lambda when inside one. There is no bare `return`; return `Unit` by
  falling off the end of a block.
- **`spawn expr`** evaluates its operand as a task (Â§6.3). Canonically the
  operand is a block or a call: `spawn { print("hi") }`.

#### Patterns

```ebnf
pattern := "_" | IDENT [ "(" [pattern_list] ")" ]
         | "-" INT | INT | FLOAT | "true" | "false" | TEXT
         | "[" [pattern_list] "]"
pattern_list := pattern ("," pattern)* ","?
```

- `_` matches anything and binds nothing.
- A bare `IDENT` with no payload is a **binding** pattern, unless the name
  is a known nullary variant constructor in scope (e.g. `None`), in which
  case it matches that variant. This resolution is by name, per Â§4.8.
- `IDENT(p1, p2, â€¦)` is a variant pattern. Subpatterns are **positional in
  declaration order**, for named payloads too (the AST stores pattern
  arguments positionally; named fields are still reachable via `.name`
  after binding the whole variant â€” see Â§5.4).
- List patterns match lists of **exactly** the same length, elementwise.
  There is no head/tail destructuring pattern in v1.
- There are no range patterns, or-patterns (`A | B`), or guards in v1.

### 4.6 String interpolation

A text literal may contain holes `{expr}`. The value is the concatenation of
the literal parts with each hole replaced by `display()` of its value
(Â§9.2; `Text` holes insert raw text). Hole scanning respects nested braces
and nested string literals, and a hole may contain any expression. A literal
brace is written `\u007b`/`\u007d` or produced by concatenation.

### 4.7 Pipelines

`a |> f(x)` desugars to `f(a, x)`; `a |> f` desugars to `f(a)` â€” the left
operand becomes the first argument. Pipelines chain left-associatively and
are the canonical way to write data transformations over lists:

```o3
party |> filter(fn(c) { c.health > 0 }) |> map(fn(c) { c.health * 2 }) |> sum()
```

### 4.8 Names, imports, and resolution

- **One global namespace.** All top-level `fn` and `type` names, and all
  variant constructor names, across the whole merged program share a single
  namespace. Duplicate definitions (including a variant name declared by two
  types) are compile-time errors. Variant constructors are referenced
  unqualified (`Ok(x)`, `Walking(1.5)`).
- **Whole-program visibility.** Every top-level declaration is visible
  everywhere in the merged program regardless of order; named functions may
  recurse and mutually recurse. A `let`-bound lambda is **not** recursive:
  the name being defined is not in scope inside its own initializer.
- **Imports** (`import "path"`) are resolved by trying, in order: relative to
  the importing file's directory with `.o3` appended; that directory with the
  path as-is; `std/` relative to the current directory (with any leading
  `std/` stripped from the import path) with `.o3` appended; the path as-is
  with `.o3` appended; the path as-is. This is the search order implemented
  in `main.rs` (`resolve_imports`).
- **Whole-program merge.** Imported files are parsed and their types and
  functions merged ahead of the importer's own. Each canonical file path is
  included **once** (diamond imports deduplicate; import cycles terminate by
  the same deduplication). There is exactly one version of anything â€” no
  version resolution exists in v1.
- **Local shadowing.** Inner bindings shadow outer ones and builtins.
  Name resolution order at a use site: locals innermost-out, then top-level
  user declarations, then builtin names (Â§9.4).
- A missing import is an error naming the path searched, with a fix hint.

## 5. Type system

### 5.1 Built-in types

| Type | Meaning |
|---|---|
| `Int` | signed 64-bit integer (the only integer runtime value) |
| `Float` | IEEE-754 binary64 |
| `Bool` | `true` / `false` |
| `Text` | UTF-8 string |
| `Bytes` | byte string (`Vec<u8>`) |
| `List<T>` | ordered list of `T` |
| `Map<K, V>` | key/value map; entries kept in insertion order (Â§8.6) |
| `Option<T>` | variants `Some(T)` (positional payload) and `None` |
| `Result<T, E>` | variants `Ok(T)` and `Err(E)` (positional payloads) |
| `Error` | built-in error payload, variant `Error(Text)`; the `E` that runtime helpers produce (Â§8.5) |
| `Unit` | the single trivial value; result of `print`, statement blocks, effectful statements |
| `fn(A, B) -> R` | function type (written in annotations, Â§4.2) |

`Option` and `Result` are ordinary variant types; `Some`, `None`, `Ok`, and
`Err` are their constructors. There is no `null` type and no nullable
annotation anywhere.

### 5.2 Fixed-size integer aliases

`I8 I16 I32 I64 U8 U16 U32 U64 F32 F64` are **aliases**, not distinct runtime
types: `I64` is `Int`, `F64` is `Float`, and the narrower names annotate the
intended range/precision of a value (used by the native backend for layout,
Â§12, and by `Bytes` element code). In the interpreter/VM all integers are
`i64` values. Materializing a value at a narrower-aliased boundary (annotated
binding, parameter, return, record/variant field) range-checks it; an
out-of-range value is a runtime failure. Aliases never change arithmetic
semantics inside an unannotated expression.

### 5.3 Records

```o3
type Point { x: Int, y: Int }
let p = Point { x: 1, y: 2 }
let q = Point { ..p, y: 3 }      // spread: copy p, override y
let sx = p.x                      // field access
```

- Construction requires exactly the declared fields (unknown or missing
  fields are errors), in any written order; the stored field order is the
  declaration order.
- At most one spread (`..expr`) per literal. Explicit fields override spread
  fields. The spread operand must be a record of the same type (inferred
  from the literal's type name when present, else from the spread operand).
- The type name in a literal may be omitted when the expected type is known
  (annotated binding, parameter, return position).
- Field access `e.name` is valid on records and on variants with named
  payloads (Â§5.4). There is no method syntax: write `push(xs, y)`, not
  `xs.push(y)`.

### 5.4 Variants

```o3
type Shape { Circle(radius: Float), Rect(w: Float, h: Float), Dot }
type Temp { Cold(Int), Warm(Int) }
```

- Construction: positional payloads by call (`Cold(-5)`), named payloads by
  named call syntax (`Circle(radius: 1.5)`), nullary variants bare (`Dot`,
  `None`).
- Matching destructures positionally in declaration order, named payloads
  included (Â§4.5) â€” that is the portable way to read a payload field.
- Field access `.name` on a variant-typed expression is well-typed only when
  *every* variant of the type declares a named payload field of that name
  and type; otherwise the checker rejects it (match first, then read the
  field from the bound payload), since the static type does not guarantee
  the field exists. At runtime, named-field lookup on a variant value
  returns the field when the constructed variant carries it and fails
  ("no field â€¦") otherwise (the `field()` lookup in `value.rs`).
- Variant names are unique across the merged program (Â§4.8), so constructors
  and patterns need no type qualification.

### 5.5 Inference and annotation

- **Boundaries are annotated.** A named `fn` declaration annotates its
  parameters and its return type at the signature. The grammar still accepts
  an omitted `->` return (the checker infers it from the body tail), but
  published and stdlib code must annotate both; a missing *parameter*
  annotation on a named `fn` is a diagnostic. (`Unknown` is an internal
  inference placeholder, never source syntax.)
- **Inside bodies, inference rules.** `let`/`var` bindings, lambda
  parameters (from the expected callback type or from use), list/map literal
  element types, and call results are inferred. An annotation, when present,
  must match the inferred type and refines it (e.g. empty list, `None`).
- **Numerics.** `Int` and `Float` are mutually compatible in arithmetic,
  comparison, and equality: the result of a mixed operation is `Float`, and
  `Int` values are consumed as `Float` where required. Runtime values are
  **not** rewritten â€” an `Int` in a `List<Float>` position stays an `Int`
  value until an operation consumes it as a float (Â§8.2). This mirrors the
  shared runtime (`value.rs`), where `as_float` accepts both.
- Conditions (`if`, `while`, `&&`, `||`, `!`) must be `Bool`. There is no
  truthiness coercion.
- Calling a non-function, wrong arity, unknown field/variant, duplicate
  binding of a parameter (positional + named), and assigning an immutable
  binding are all compile-time diagnostics when statically known.
- User types are invariant and non-generic (Â§4.2). `List<T>`/`Map<K,V>`/
  `Option<T>`/`Result<T,E>` element types must match exactly, modulo the
  numeric compatibility above.

### 5.6 What the checker guarantees

`o3 check` (and the check phase of `run`/`build`) verifies, whole-program:
name resolution and duplicates, boundary annotations, type compatibility,
match exhaustiveness (Â§8.4), effect containment (Â§6), assignment legality,
and import resolution. Programs passing the checker can still hit **runtime
failures** (Â§8.1) â€” the checker proves types and effects, not termination or
bounds. Runtime values are dynamically tagged, so the VM/interpreter remain
the ultimate enforcers of the semantics in Â§8.

## 6. Effects

### 6.1 The effect set

Effects are declared in `!{â€¦}` after a signature (or after a lambda's
parameters, Â§4.3). The closed set is:

| Effect | Meaning | Introduced by |
|---|---|---|
| `io` | console and filesystem I/O | `print`, `print_line`, `fs.read_text`, `fs.write_text`, `fs.exists` |
| `time` | reading the clock | `time.now`, `now` |
| `rand` | consuming/seeding the PRNG | `rand.int`, `rand.float`, `rand.seed` (+ `_` aliases) |
| `net` | network access | `net.get` |
| `spawn` | creating a task | `spawn` expression / `spawn` builtin |

No declaration means **pure**: the body and everything it (transitively)
calls must be effect-free. Declaring an unknown effect name is an error.

### 6.2 Containment

- A function's declared effects must be a **superset** of the effects used in
  its body, including effects of called functions and of callbacks passed to
  higher-order builtins. Declaring an effect that goes unused is allowed
  (checker warning `W_UNUSED_EFFECT`), never an error.
- Calling an effectful function from a context lacking that effect is an
  error with a fix naming the effect to add.
- Higher-order builtins (`map`, `filter`, â€¦ Â§9.4) add no effects of their
  own: they inherit their callback's effects. A pure `map` over a pure
  callback is pure.
- `main` may declare effects; `o3 run` imposes no restriction. A runnable
  file's `main` is the entry point (Â§10.1).

### 6.3 `spawn` in v1

`spawn expr` runs the task **deterministically and synchronously at the spawn
point, in program order**, and returns an `Int` task id (1 for the first
spawn in a process, increasing by 1 per spawn). Side effects of the task are
therefore observed exactly where the `spawn` appears. The message-passing
task interface is the contract: today's synchronous execution is an
implementation choice behind that interface, and portable programs must not
depend on concurrency, timing, or shared mutable state (closures capture by
value snapshot, Â§8.3, so there is no shared state to race on).

## 7. Immutability and values

- All data values (`Int`, `Float`, `Bool`, `Text`, `Bytes`, `List`, `Map`,
  records, variants) are **immutable snapshots**. Passing, returning,
  assigning a `var`, or capturing in a closure copies the value (the native
  backend may share immutable storage internally only where unobservable).
- "Updating" a collection returns a new collection: `push(xs, x)`,
  `insert(m, k, v)`, record spread (Â§5.3). The original binding is unchanged.
- The only mutation in the language is rebinding a `var` with an assignment
  statement (Â§4.4). There is no pointer, reference, or aliasing concept
  exposed to the programmer (Â§2, rule 5).

## 8. Semantics

### 8.1 Three failure channels (kept strictly separate)

1. **Compile-time diagnostics** â€” errors/warnings with spans and fixes (Â§10.2).
2. **`Result` errors** â€” ordinary data. `Err(e)` values flow through programs
   and are handled by `match` or propagated by `?` (Â§8.5). This is how all
   *expected* failures (parse failures, missing files) are reported.
3. **Runtime failures** â€” fatal, uncatchable, terminate the run with
   `o3: runtime error: <message>` on stderr and exit code 1. Raised by:
   integer overflow/division by zero (Â§8.2), out-of-bounds index (Â§8.6),
   non-`Bool` condition reaching the runtime, calling a non-function,
   arithmetic on non-numbers, `len` of an unsupported type, iterating a
   non-list, unknown builtin, and narrow-alias range violations (Â§5.2).
   The exact message strings come from the shared runtime (`value.rs`);
   conformance tests pin behavior, not prose.

Evaluation order is **left-to-right** everywhere it is observable: binary
operands, call arguments, literal elements, pipe desugaring â€” except `&&`
and `||`, which **short-circuit** (the right operand is not evaluated when
the left decides the result).

### 8.2 Arithmetic and numerics

- `Int` arithmetic is **checked `i64`**: `+ - * / %` and unary `-` overflow,
  division/modulo by zero, and `Int` min Ã· âˆ’1 are runtime failures
  ("integer overflow", "division by zero"). Division truncates toward zero;
  `%` takes the dividend's sign (Rust semantics).
- `Float` arithmetic is IEEE-754 binary64 and **deterministic**: the same
  operations in the same order produce bit-identical results on every
  backend. Float division by zero yields Â±âˆž/NaN per IEEE (it is *not* a
  failure); `sqrt` of a negative is NaN. Compilers/backends must preserve
  the sequential rounding of reductions (Â§12): a parallel float reduction
  whose result differs in any bit from the sequential fold is a miscompile.
- Mixed `Int`/`Float` arithmetic promotes the `Int` operand to `Float`.
- `Text + Text` concatenates; `List + List` concatenates (new list).
- Comparisons `< <= > >=` are defined on numbers (mixed ok), `Text`
  (lexicographic by Unicode scalar), and `Bool` (`false < true`); anything
  else is a failure. Equality `==`/`!=` is structural on data values with one
  numeric exception: `Int`/`Float` compare by numeric value. Map equality is
  entrywise in stored (insertion) order (Â§8.6). Equality on functions exists
  in the runtime but is unspecified â€” portable programs do not compare
  function values.
- Range `a..b` (both operands `Int`) evaluates to the list `[a, b)` â€” empty
  when `a >= b`. It is an eager list value in the reference semantics; the
  native backend may fuse it into a loop only when unobservable (Â§12).

### 8.3 Bindings, scope, closures

- Scoping is lexical. Inner bindings shadow outer ones. Bindings do not
  escape their block except through returned values and closure captures.
- A `for` variable is a fresh immutable binding per iteration. Parameters
  are immutable. `var` bindings may be reassigned by assignment statements in
  nested blocks of the **same function activation**.
- **Closures capture their environment by value snapshot** at creation time
  (DECISIONS D4). Later mutations of captured `var`s are not visible inside
  the closure, captured bindings are immutable inside the closure body, and
  a closure's captures do not change between calls. Mutual recursion between
  named functions does not go through captures (Â§4.8).

### 8.4 `match` and exhaustiveness

Arms are tried in order; the first matching arm's body is the value.
Pattern bindings are fresh per arm. The checker requires **exhaustiveness**
over the scrutinee's static type:

- Always exhaustive: a wildcard `_` arm, or a binding arm.
- Variants: every variant of the type must be covered (payload subpatterns
  must themselves be exhaustive, recursively: e.g. `Some(_)` covers `Some`,
  `Some(0)` does not).
- `Bool`: both `true` and `false`. `Option`: `Some` + `None`. `Result`:
  `Ok` + `Err`.
- Literals (`Int`, `Float`, `Bool`, `Text`) and list patterns are exhaustive
  only via the rules above; finite literal sets never suffice for
  `Int`/`Float`/`Text`.
- Non-exhaustive `match` is an error with a fix suggesting the missing arm
  or a `_` arm. An unreachable arm (after a catch-all) is a warning.

### 8.5 `Result`, `Option`, and `?` propagation

- Runtime helpers build `Err(Error("message"))`: the payload of `Err` is the
  built-in `Error` variant wrapping a `Text` message. User code may use any
  error type `E` in `Result<T, E>`.
- Postfix `expr?` requires `expr: Result<T, E>`. On `Ok(v)` it yields `v`.
  On `Err(e)` it propagates: evaluation of the enclosing function stops and
  that function returns `Err(e)` â€” which requires the enclosing function
  (named or lambda) to itself return `Result<_, E>` with the same `E`.
  `?` on `Option` is **not** defined in v1; handle `Option` with `match`.
- Returning an `Err(â€¦)` value explicitly, or falling off the end with an
  `Err` tail expression, is equivalent to propagation for the caller.

### 8.6 Collections, indexing, iteration

- `xs[i]`, `text[i]`, `bytes[i]` (Int index) yield the element / one-Unicode-
  scalar `Text` / `Int` byte. Out-of-range (including negative) is a runtime
  failure. Indexing is the trapping operation; the safe alternative is
  `get(xs, i) -> Option<T>` (Â§9.4), which returns `None` out of range.
- `m[k]` on a `Map` is `get(m, k) -> Option<V>`: key absence is ordinary data
  (`None`), not a failure.
- Map literals with a duplicate key keep the **last** value at the **first**
  occurrence's position (mirroring `insert`). Map iteration order everywhere
  (keys, values, display, JSON) is insertion order â€” there is no hash order
  anywhere in the language.
- `for x in xs` iterates a `List<T>` in order; `for i in lo..hi` iterates the
  range list. Iterating anything else is an error/failure in v1 â€” use
  `keys(m)` to iterate map keys. `while` iterates while its `Bool` condition
  holds; the body value is discarded.
- `if` without `else` as a statement yields `Unit` when the condition is
  false; in tail/value position a missing `else` means the `Unit` branch,
  so the overall type must then be compatible with `Unit`.

### 8.7 Determinism

A program's output is fully determined by its source and inputs, except for
the `time` effect (`time.now` returns epoch milliseconds at execution).
In particular: `rand` is seeded deterministically per process and seeded
programs are bit-identical across runs and backends (Â§9.5, DECISIONS D9);
`spawn` tasks run synchronously in order (Â§6.3); float operations round
identically everywhere (Â§8.2); map order is insertion order (Â§8.6). No
wall-clock, address, or hash seed may leak into observable behavior.

## 9. Values, display, builtins

### 9.1 Runtime values

The shared runtime (`value.rs`) represents: `Int(i64)`, `Float(f64)`,
`Bool`, `Text(String)`, `Bytes(Vec<u8>)`, `List(Vec<Value>)`,
`Map(Vec<(Value, Value)>)`, `Record { ty, fields }`,
`Variant { ty, name, args, fields }`, `Closure`, `Builtin(name)`, and
`UserFn(name)`. Functions are values: named functions, lambdas, and builtin
names may be passed, returned, and stored in records/lists.

### 9.2 Display and debug formatting

Two renderings exist and are both normative:

- **`display()`** â€” used by `print`, interpolation holes, `to_text`, and
  `o3` REPL results. `Text` renders raw (no quotes); `Int` decimal; `Bool`
  as `true`/`false`; `Bytes` as a Rust-style byte list (`[104, 105]`);
  `List`/`Map` render with their elements in *debug* form (below);
  records as `Ty { f: v, â€¦ }` (a field-less record renders as just `Ty`);
  variants as their name (`None`, `Dot`), `Name(argsâ€¦)` for positional
  payloads, `Name(f: v, â€¦)` for named payloads; closures as `<fn>`,
  named functions `<fn name>`, builtins `<builtin name>`; `Unit` renders
  as `Unit`.
- **`debug()`** â€” like `display()`, except `Text` is quoted/escaped as a
  JSON string. Container rendering uses `debug()` for elements, so
  `print(["a"])` prints `["a"]` while `print("a")` prints `a`.

**Float printing** (DECISIONS D8): an integral float with `|f| < 1e15`
prints with one decimal (`3.0`); otherwise Rust's shortest-round-trip
formatting is used. The same rule applies inside containers and JSON.

### 9.3 JSON encoding of values

`json_encode` (Â§9.4) is deterministic and defined by the shared runtime:

| Value | JSON |
|---|---|
| `Int`, `Float`, `Bool` | number / number (float rule Â§9.2) / `true`Â·`false` |
| `Text`, `Bytes` | JSON string (Bytes: lossy UTF-8 text) |
| `List` | array, in order |
| `Map` | object; keys stringified by `display()`, insertion order |
| `Record` | object of fields, declaration order |
| Variant `Option`: `Some(v)` / `None` | `v` / `null` |
| Variant, named payload | object of named fields |
| Variant, 1 positional arg | the argument itself |
| Variant, 0 args (non-Option) | its name as a string |
| Variant, â‰¥2 positional args | array of arguments |
| anything else (functions) | its `display()` text as a string |

`json_decode` parses JSON into generic values: objects â†’ `Map<Text, Value>`
(source order preserved, duplicate keys kept as separate entries),
arrays â†’ `List`, `null` â†’ `None`, `true`/`false` â†’ `Bool`, strings â†’
`Text`, numbers â†’ `Int` if they parse as `i64` else `Float`. The result is
`Result<Value, Error>`; invalid JSON is `Err(Error("invalid JSON: â€¦"))`.

### 9.4 Builtin functions

The authoritative name set is `BUILTIN_NAMES` in `value.rs`; every name below
is resolvable as a value and callable. Dotted names (`fs.read_text`,
`rand.int`, `time.now`, `json.decode`, `net.get`) are single builtin names,
resolved before field-access semantics (Â§4.8). Effects are per Â§6.1;
higher-order builtins inherit their callback's effects. Unless stated, a
wrong-typed argument is a runtime failure (checker error when statically
known).

**Output and conversion**

| Builtin | Signature | Semantics |
|---|---|---|
| `print`, `print_line` | `(x) -> Unit`, `() -> Unit` | writes `display(x)` + newline to stdout (`print()` writes just the newline); `io` |
| `to_text` | `(x) -> Text` | `display(x)` |
| `to_int` | `(Int\|Float) -> Int`; `(Text) -> Result<Int, Error>` | truncates toward zero; text: trimmed `i64` parse, failure is `Err` |
| `to_float` | `(Float\|Int) -> Float`; `(Text) -> Result<Float, Error>` | as `to_int` with `f64` |
| `parse_int` | `(x) -> Result<Int, Error>` | parses `display(x)` trimmed as `i64` |
| `parse_float` | `(x) -> Result<Float, Error>` | parses `display(x)` trimmed as `f64` |

**Numeric**

| Builtin | Signature | Semantics |
|---|---|---|
| `abs` | `(Int) -> Int`, `(Float) -> Float` | absolute value |
| `sqrt` | `(number) -> Float` | square root (negative â†’ NaN) |
| `floor`, `ceil`, `round` | `(number) -> Int` | Rust semantics; `round` is half away from zero |
| `min`, `max` | `(a, b) -> Int\|Float`; `(xs) -> Option<T>` | two numbers: smaller/larger (`Float` if either is `Float`). One list: extreme element, `None` for empty list |
| `sum` | `(xs) -> Int\|Float` | checked `Int` sum (overflow fails); `Float` if any element is `Float`; empty `Int` list â†’ `0` |

**Lists, text, maps**

| Builtin | Signature | Semantics |
|---|---|---|
| `len` | `(Text\|List\|Map\|Bytes) -> Int` | `Text` counts Unicode scalars, not bytes |
| `push` | `(xs, x) -> List<T>` | new list with `x` appended; original unchanged |
| `concat` | `(xs, ys) -> List<T>`; `(s, t) -> Text` | concatenation |
| `range` | `(hi) -> List<Int>`; `(lo, hi) -> List<Int>` | `[lo, hi)`; one-arg form is `[0, hi)`; empty when `lo >= hi` |
| `first`, `last` | `(xs) -> Option<T>` | ends of list; `None` when empty |
| `is_empty` | `(List\|Text\|Map) -> Bool` | emptiness |
| `contains` | `(Text, sub) -> Bool`; `(xs, x) -> Bool` | substring / membership by Â§8.2 equality |
| `split` | `(s, sep) -> List<Text>` | split on separator; empty separator yields `[s]` |
| `join` | `(xs, sep) -> Text` | `display()` of elements joined by `sep` |
| `trim`, `upper`, `lower` | `(Text) -> Text` | whitespace trim; Unicode case mapping |
| `starts_with`, `ends_with` | `(Text, Text) -> Bool` | prefix/suffix test |
| `reverse` | `(List\|Text) -> same` | reversed order (Text by scalar) |
| `keys`, `values` | `(Map) -> List` | keys / values in insertion order |
| `get` | `(Map, k) -> Option<V>`; `(List, i) -> Option<T>` | safe lookup; out-of-range/missing â†’ `None` |
| `insert` | `(Map, k, v) -> Map` | new map; existing key replaced in place |
| `text_of_bytes` | `(Bytes) -> Result<Text, Error>` | lossy UTF-8 decode (invalid sequences become U+FFFD, so it does not fail in v1) |
| `bytes_of_text` | `(Text) -> Bytes` | UTF-8 bytes |

**JSON** â€” `json_encode(x) -> Text` (Â§9.3); `json_decode(s) -> Result<_, Error>`
(Â§9.3). Canonical names are `json_encode` and `json_decode`; the alias
`json.decode` is also a builtin name. (The runtime additionally accepts the
spelling `json.encode`.)

**Filesystem, time, random, network, tasks** (`io`/`time`/`rand`/`net`/`spawn`
effects respectively)

| Builtin | Signature | Semantics |
|---|---|---|
| `fs.read_text` | `(path: Text) -> Result<Text, Error>` | whole file as text; I/O failure is `Err` with the path and OS error |
| `fs.write_text` | `(path, content) -> Result<Unit, Error>` | writes `display(content)`; creates/truncates |
| `fs.exists` | `(path) -> Bool` | existence test |
| `time.now`, `now` | `() -> Int` | epoch milliseconds now (the one nondeterministic builtin) |
| `rand.int`, `rand_int` | `(bound: Int) -> Int` | uniform in `[0, bound)`; `bound <= 0` fails |
| `rand.float`, `rand_float` | `() -> Float` | uniform in `[0.0, 1.0)`, 53-bit precision |
| `rand.seed` | `(n: Int) -> Unit` | reseeds the per-process PRNG (Â§9.5) |
| `net.get` | `(url: Text) -> Result<Text, Error>` | **v1: always `Err`** â€” no network stack is linked in this build; the `net` effect and signature are the interface |
| `spawn` | task expression â†’ `Int` (Â§6.3) | declares/executes a task; primarily the `spawn` expression form |

### 9.5 Higher-order builtins and `rand`

Callback builtins (collection first, callback second â€” pipe-friendly):

| Builtin | Signature | Semantics |
|---|---|---|
| `map` | `(xs, f: fn(T) -> U) -> List<U>` | elementwise, order preserved |
| `filter` | `(xs, p: fn(T) -> Bool) -> List<T>` | elements satisfying `p` |
| `fold` | `(xs, init, f: fn(A, T) -> A) -> A` | left fold in order |
| `reduce` | `(xs, f: fn(T, T) -> T) -> Option<T>` | fold with first element as seed; `None` on empty |
| `any` | `(xs, p) -> Bool` | true iff some element satisfies `p`; short-circuits; empty â†’ `false` |
| `all` | `(xs, p) -> Bool` | true iff every element satisfies `p`; short-circuits; empty â†’ `true` |
| `find` | `(xs, p) -> Option<T>` | first satisfying element; short-circuits |
| `sort_by` | `(xs, key: fn(T) -> K) -> List<T>` | **stable** ascending sort by key; keys must be comparable (Â§8.2) |
| `zip_with` | `(xs, ys, f: fn(A, B) -> C) -> List<C>` | pairs elements; length is `min(len(xs), len(ys))` (truncates) |

**`rand` algorithm (normative).** SplitMix64 with a per-process 64-bit state,
seeded at process start to the fixed constant `0x853c49e6748fea9b` (so an
unseeded program still gets the same sequence every run). `rand.seed(n)` sets
the state to `n XOR 0x853c49e6748fea9b`. Each draw advances the state by
`0x9e3779b97f4a7c15` and applies the SplitMix64 finalizer. `rand.int(b)` is
`draw mod b`; `rand.float()` is `(draw >> 11) / 2^53`. All backends must
reproduce this sequence exactly (DECISIONS D9) â€” it is part of the language
semantics, pinned by conformance tests.

## 10. CLI

Binary `o3` (Cargo package `o3` 0.1.0). `o3` with no arguments, `--help`,
`-h`, or `help` prints usage to stdout and exits 0. `--version`/`-V`/`version`
prints `o3 0.1.0 (<os> <arch>)`. An unknown command prints usage to stderr and
exits 2. A missing required file argument exits 2 with per-command usage.
Source/diagnostic output goes to stderr or stdout exactly as specified per
command; program stdout is never polluted by the tool itself except where
noted.

### 10.1 `o3 run <file.o3> [--backend interp|vm]`

Loads the file, resolves imports, **checks first** (check failure â†’ exit 1,
program not run), then runs. Default backend is `vm` (instant start, no
`rustc` invocation); `--backend interp` runs the reference interpreter.
A runnable file must define `fn main(â€¦)`; `main`'s return value is discarded
and the exit code is 0 on normal completion. On success, a timing line
`(o3 run: N ms)` is printed to **stderr** (stdout carries program output
only). Runtime failure â†’ `o3: runtime error: <msg>` on stderr, exit 1.

### 10.2 `o3 check <file.o3> [--json]`

Type/effect check (Â§5.6) without running. Human form prints each diagnostic
rendered (Â§10.7) to stderr; exit 0 iff no `error`-severity diagnostics
(warnings alone pass), else 1. `--json` prints exactly one JSON object to
stdout (DECISIONS D7):

```json
{"ok":true,"diagnostics":[â€¦]}
```

`ok` is `false` iff any diagnostic has severity `error`. In `--json` mode,
parse errors, import failures, and even unreadable files are reported in the
same JSON shape (never as prose), so agents get one parseable contract.

### 10.3 `o3 fmt <file.o3> [--check]`

Parses the single file (no import resolution, no type check) and rewrites it
in place in canonical form. `--check` instead exits 1 if the file differs
from its canonical form (message names the file and the fix command), 0 if
already canonical. Parse failure prints the diagnostic and exits 1 leaving
the file untouched.

### 10.4 `o3 build <file.o3> [-o out | --out out] [--profile] [--no-parallel] [--emit-rust path]`

Builds the fastest native binary (Â§12). Checks first (exit 1 on failure,
nothing built). Output defaults to the source stem (`<stem>.exe` on Windows,
`<stem>` elsewhere). `--emit-rust <path>` also writes the generated Rust
source for inspection. `--no-parallel` disables parallel execution in the
generated code. `--profile` requests the profiled build configuration
(DECISIONS D13 â€” in v1 an explicit selection of the maximum optimization
settings, not an instrumented PGO run). A build failure (including an
unsupported construct for the native subset, or a missing `rustc`) exits 1
with the reason; `build` never silently substitutes a VM executable that
looks native. The generated program is equally runnable via `o3 run`.

### 10.5 `o3 test [dir]`

Runs the conformance suite (default `tests/conformance`). Every `*.o3` file
(recursively, excluding any `negative/` directory â€” negative tests are
checked separately) is run **twice**, once per backend (`vm`, then
`interp`), by invoking the `o3` binary as a subprocess. If a sibling
`<name>.expected` file exists, the program's stdout (trimmed) must equal its
content (trimmed) and the exit status must be success. Prints `PASS`/`FAIL`
per file per backend, details for failures, and a `passed/failed` summary;
exit 0 iff nothing failed. The suite is the shared definition of backend
semantics (Â§12.4).

### 10.6 `o3 bench`, `o3 repl`, `o3 doc`, `o3 mcp`

- **`o3 bench`** â€” if `bench/run_bench.py` exists, runs it with `python` and
  propagates its exit code; else if `bench/RESULTS.md` exists, prints it;
  else errors (exit 1) directing to `bench/README.md`.
- **`o3 repl`** â€” line-at-a-time interactive loop (multi-line input is not
  supported in v1). Each line is tried as declarations first: a line
  containing `fn`/`type` declarations appends them to the session's program
  and prints `defined`. Otherwise the line is evaluated as an expression or
  statement (`let x = â€¦`, assignments, calls) in the persistent environment
  and definitions; the result is printed via `display()` unless it is
  `Unit` (suppressed). The line `?` prints a one-line help. EOF quits.
  Diagnostics are printed, never fatal to the session.
- **`o3 doc`** â€” scans `std/` then `examples/` (relative to the current
  directory) for `*.o3` files, sorted, and prints each `type`/`fn` with its
  `///` doc text, followed by the builtin list. If neither directory exists,
  says so. (Note the cwd-relative lookup, same limitation as imports Â§4.8.)
- **`o3 mcp`** â€” the MCP server of Â§11.

### 10.7 Diagnostics format

Every diagnostic is an object with fields `code` (string), `severity`
(`"error"`|`"warning"`), `message`, `file`, `line`, `column` (1-based),
`span` (`{"start":â€¦, "end":â€¦}` byte offsets), and `fix` (string or `null`).
The human rendering is:

```
<file>:<line>:<column>: <severity> [<code>]: <message>
  <source line>
  <spaces>^
  fix: <fix>          (when present)
```

Codes are implementation-defined strings (stable within a release; consumers
must key on `severity` and fields, never on message prose). A `fix`, when
present, is the concrete correction an agent or editor should apply.

## 11. MCP server (`o3 mcp`)

JSON-RPC 2.0, one JSON object per line on stdin/stdout, responses flushed per
request; blank lines are ignored. Methods: `initialize` (protocol
`2024-11-05`, capabilities `{tools:{}}`, serverInfo `o3` `0.1.0`),
`tools/list`, `tools/call`, `ping`; anything else is error `-32601`.

| Tool | Input | Result (text content) |
|---|---|---|
| `o3_check` | `source`, optional `file` | the `--json` diagnostics object (Â§10.2) as text |
| `o3_format` | `source` | canonically formatted source, or `error: â€¦` |
| `o3_run` | `source` | runs the source (must define `main`) on the **interpreter** backend via a temp file; returns `display()` of `main`'s return value, or `error: â€¦`. Known v1 limitation: the program's own `print` output goes to the server process's stdout rather than being captured into the tool result |
| `o3_symbols` | `source` | one line per top-level symbol: `type Name` / `fn name(p1, p2)` |

Tool results are returned as MCP text content
(`{"type":"text","text":â€¦}`).

## 12. Performance architecture

### 12.1 Whole-program compilation

All imports are merged into one program (Â§4.8) and compiled with full
knowledge of every function: inlining and specialization across former
"module" boundaries, no ABI to preserve, exactly one version of each
declaration. Compilation starts from the checker's whole-program analysis
(`types::analyze` â†’ `TypeInfo`).

### 12.2 Backends and conformance

Three execution strategies, one semantics:

1. **Interpreter** (`--backend interp`) â€” reference semantics.
2. **Bytecode VM** (default for `run`) â€” a stack bytecode VM; a call frame is
   an environment plus a value stack and calls recurse in the host (Rust)
   implementation (DECISIONS D14; recursion depth in v1 is therefore bounded
   by the host stack â€” unbounded recursion is a host crash, not a language
   feature; conformance tests stay within sane depths).
3. **Native** (`build`) â€” o3 is transpiled to typed Rust and compiled with
   `rustc -o3 -C target-cpu=native -C lto=fat` (DECISIONS D2). The native
   backend covers a **typed subset** in v1: anything outside it is a clear
   build error naming the construct, and the same program remains runnable
   on the VM. `rustc`/LLVM is used precisely because LLVM auto-vectorizes
   and Cranelift does not.

For any program in the typed subset, all three must produce identical stdout.
The conformance suite (Â§10.5) pins interpreter â‰¡ VM; the benchmark harness
verifies native checksums before timing (Â§13.2).

### 12.3 Optimizations (native backend)

- **Auto-parallelism.** Pure list pipelines (`map`/`filter`/`sort_by` and
  fusable chains) may be parallelized with a runtime size check, preserving
  element order. Purity/effects (Â§6) are what license reordering; effectful
  code is never reordered. Reductions preserve sequential semantics
  bit-for-bit (Â§8.2) â€” integer/text reductions may be restructured only when
  the result is provably identical; float reductions stay in sequential
  order unless an identical-order scheme is proven.
- **Auto-SIMD.** Numeric kernels over `List<Float>`/`List<Int>` are generated
  in a form LLVM's vectorizer recognizes (contiguous slices, no aliasing
  surprises, no bounds-check residue where provable). The o3 programmer
  writes the scalar loop.
- **Automatic layout.** Records become Rust structs whose physical field
  order is chosen for cache/alignment; the *semantic* order (display, JSON,
  cross-backend equality) remains declaration order and must be restored at
  those boundaries (Â§5.3). Lists are contiguous `Vec<T>`; maps stay
  insertion-ordered vectors of pairs in v1 (correctness of order semantics
  over hashing, Â§8.6); enums mirror variants; fixed-size aliases (Â§5.2) map
  to Rust fixed-width types with checked boundary conversions. Bulk
  temporaries may use arena allocation where lifetimes are provably scoped.
- **Zero-cost safety.** Bounds/overflow/index checks exist semantically
  (Â§8) but are elided only where the compiler proves them redundant; safety
  is never traded away for speed silently â€” a proof failure keeps the check.
- **Ownership without syntax.** Scoped borrows and ownership are inferred by
  the backend (Â§2 rule 5); no annotations, no user-visible borrow errors.
- **Constant evaluation.** Pure constant expressions may be folded at compile
  time (literal arithmetic, constant ranges/lists) **only** when the fold is
  exact and cannot fail; a fold that would overflow/divide by zero is left
  as runtime code so the failure channel stays identical across backends.
- **Profile flag.** `--profile` (Â§10.4, DECISIONS D13) selects
  opt-level 3 + fat LTO + `target-cpu=native` explicitly. True
  instrumentation-based PGO (instrumented run â†’ profile data â†’ optimized
  build) is deferred and will be logged as such, never faked.

### 12.4 Semantics is defined by the suite

Where two backends disagree, at least one is wrong; `o3 test` (Â§10.5) is the
arbiter, and this spec is amended (by Lane 1) only with a test that pins the
new behavior. Benchmarks (Â§13.2) additionally require identical output
checksums across o3-native, Rust, and Python before any timing counts.

## 13. Appendix: example and benchmark programs

File lists are the v1 targets owned by the Stdlib/Examples lane
(`examples/`, `std/`, `bench/`). `examples/01_hello.o3` is referenced by the
README quick-start, so that name is fixed.

### 13.1 The 20 example programs (`examples/`)

| # | File | Exercises |
|---|---|---|
| 01 | `01_hello.o3` | `main`, `print`, `io` effect |
| 02 | `02_arithmetic.o3` | Int/Float arithmetic, checked overflow behavior, precedence |
| 03 | `03_fizzbuzz.o3` | `for` over ranges, `if`/`else`, `match` on `Int` patterns via modulo, interpolation |
| 04 | `04_text.o3` | `Text`: `split`/`join`/`trim`/`upper`/`lower`/`contains`, string `+`, interpolation |
| 05 | `05_collections.o3` | `List`/`Map` literals, `push`/`insert`/`get`/`keys`/`values`, indexing, `for` |
| 06 | `06_records.o3` | record type, field access, spread update, record functions |
| 07 | `07_variants.o3` | variant type with named + positional payloads, exhaustive `match` |
| 08 | `08_option_result.o3` | `Option`/`Result`, `?` propagation, `parse_int` chains, `Error` payloads |
| 09 | `09_higher_order.o3` | lambdas, `map`/`filter`/`fold`, pipelines, function values |
| 10 | `10_closures.o3` | closure capture-by-snapshot semantics, returned lambdas |
| 11 | `11_var_loops.o3` | `var`, assignment statements, `while` accumulation |
| 12 | `12_pipeline.o3` | the `party_power` pipeline: records in a list, `filter`/`map`/`sum` |
| 13 | `13_json.o3` | `json_encode`/`json_decode` of records, variants, `Option` |
| 14 | `14_files.o3` | `fs.read_text`/`fs.write_text`/`fs.exists`, `Result` + `?`, word count |
| 15 | `15_recursion.o3` | recursive variant (tree), recursive `fn`, `match` traversal |
| 16 | `16_search_sort.o3` | `sort_by`, `find`, `any`/`all`, `min`/`max`, `zip_with` |
| 17 | `17_random.o3` | `rand.seed` determinism: same seed, same sequence, every backend |
| 18 | `18_effects.o3` | pure vs. `!{io,time,rand,spawn}` functions, `time.now`, deterministic `spawn` |
| 19 | `19_game_of_life.o3` | nested lists as a grid, nested loops, step function |
| 20 | `20_mandelbrot.o3` | nested `Float` loops, deterministic ASCII-art output (small grid) |

### 13.2 Benchmark programs (`bench/`)

Each o3 program has a Rust baseline (compiled `rustc -o3 -C target-cpu=native
-C lto=fat`, the same flags as o3 native builds) and a Python baseline
(DECISIONS D11 â€” no C/Go baselines exist on this machine). The harness
(`bench/run_bench.py`, behind `o3 bench`) must: verify all three outputs are
identical (checksum/stdout) before timing; time with â‰¥1 warmup and â‰¥5 runs,
reporting the median; and record per-benchmark o3/Rust/Python times with
ratios plus the suite geomean in `bench/RESULTS.md`, with machine/toolchain
versions. That file is the only source of performance claims (Â§1).

| Benchmark | o3 file (`bench/o3/`) | Workload |
|---|---|---|
| numeric sum | `numeric_sum.o3` | checked `Int` summation over a large range/list â€” loop + overflow-check cost |
| float dot product | `float_dot.o3` | `List<Float>` dot product â€” the auto-SIMD showcase |
| pipeline | `pipeline.o3` | filter/map/sum over generated records â€” fusion + parallel pipeline |
| sort | `sort_ints.o3` | `sort_by` over a large `List<Int>` |
| word count | `word_count.o3` | text split + counting into a `Map` â€” data-first ergonomics under load |
| json round-trip | `json_roundtrip.o3` | decode â†’ transform â†’ encode a nested document |
| mandelbrot | `mandelbrot.o3` | float escape-time grid with a checksum â€” pure numeric kernel |
| game of life | `game_of_life.o3` | repeated grid steps over nested lists â€” layout-sensitive |
| fib | `fib.o3` | naive recursive `fib` â€” call/inlining overhead baseline |
| tree sum | `tree_sum.o3` | recursive variant traversal + sum â€” records/variants at scale |

## 14. Versioning notes

- Language version keyed to the `o3` binary version (`0.1.0` in v1): spec
  changes that alter accepted syntax or semantics bump it.
- Reserved words and effect names are additive-only: v1 reserves even unused
  vocabulary so future constructs never collide with identifiers.
- Diagnostic message prose is unstable; the JSON fields (Â§10.7) and the
  constructs named by codes are the contract.
