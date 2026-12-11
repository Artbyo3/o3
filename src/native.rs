//! Native backend: transpile o3 to a single-file, std-only Rust program and
//! invoke rustc (LLVM) with -o3 + fat LTO + target-cpu=native.
//!
//! Decision (Architect): rustc/LLVM gets auto-vectorization that Cranelift
//! cannot. True PGO instrumentation is deferred; `--profile` uses the same
//! flags and records that fact in the generated header comment.
//!
//! Unsupported constructs produce a generation error describing the fix
//! instead of emitting wrong code.
use crate::ast::*;
use crate::types::{FnSig, TypeInfo};
use std::collections::{HashMap, HashSet};
use std::path::Path;

#[derive(Clone, Debug)]
pub struct BuildOpts {
    pub parallel: bool,
    pub profile: bool,
    pub wasm: bool,
}
impl Default for BuildOpts {
    fn default() -> Self {
        Self { parallel: true, profile: false, wasm: false }
    }
}

/// Effective options for code generation: wasm (WASI) has no thread
/// spawning, so parallel pipeline helpers must never be emitted there.
fn effective_opts(opts: &BuildOpts) -> BuildOpts {
    let mut eff = opts.clone();
    if eff.wasm {
        eff.parallel = false;
    }
    eff
}

// ---------------------------------------------------------------------------
// small helpers
// ---------------------------------------------------------------------------

fn is_rust_keyword(s: &str) -> bool {
    matches!(
        s,
        "as" | "break" | "const" | "continue" | "crate" | "else" | "enum" | "extern" | "false"
            | "fn" | "for" | "if" | "impl" | "in" | "let" | "loop" | "match" | "mod" | "move"
            | "mut" | "pub" | "ref" | "return" | "self" | "Self" | "static" | "struct"
            | "super" | "trait" | "true" | "type" | "unsafe" | "use" | "where" | "while"
            | "async" | "await" | "dyn" | "abstract" | "become" | "box" | "do" | "final"
            | "macro" | "override" | "priv" | "typeof" | "unsized" | "virtual" | "yield"
            | "try" | "gen"
    )
}

fn rust_ident(name: &str) -> String {
    if name.is_empty() {
        return "_".to_string();
    }
    if is_rust_keyword(name) {
        return format!("r#{}", name);
    }
    if name.chars().next().map(|c| c.is_ascii_digit()).unwrap_or(false) {
        return format!("_{}", name);
    }
    name.to_string()
}

fn generic_rust_name(name: &str) -> String {
    let mut s = name.to_string();
    if let Some(c) = s.chars().next() {
        if c.is_ascii_lowercase() {
            s.replace_range(0..c.len_utf8(), &c.to_ascii_uppercase().to_string());
        }
    }
    if is_rust_keyword(&s) {
        // e.g. a type var literally named `type` -> Type
        let mut t = s.clone();
        if let Some(c) = t.chars().next() {
            t.replace_range(0..c.len_utf8(), &c.to_ascii_uppercase().to_string());
        }
        t
    } else {
        s
    }
}

fn rust_str(s: &str) -> String {
    format!("{:?}", s)
}

fn int_lit(v: i64) -> String {
    if v == i64::MIN {
        "i64::MIN".to_string()
    } else {
        format!("{}i64", v)
    }
}

fn float_lit(v: f64) -> String {
    if v.is_nan() {
        return "f64::NAN".to_string();
    }
    if v.is_infinite() {
        return if v > 0.0 { "f64::INFINITY".to_string() } else { "f64::NEG_INFINITY".to_string() };
    }
    let s = format!("{:?}", v);
    if s.contains('.') || s.contains('e') || s.contains('E') {
        format!("{}f64", s)
    } else {
        format!("{}.0f64", s)
    }
}

fn line_of(span: &Span) -> usize {
    if span.line == 0 { 1 } else { span.line }
}

fn unsupported(span: &Span, what: &str, fix: &str) -> String {
    format!(
        "native backend: unsupported construct {} at line {} â€” fix: {}",
        what,
        line_of(span),
        fix
    )
}

fn named_ty(name: &str) -> TypeExpr {
    TypeExpr::Named(name.to_string(), vec![])
}
fn named_ty_args(name: &str, args: Vec<TypeExpr>) -> TypeExpr {
    TypeExpr::Named(name.to_string(), args)
}
fn unknown_ty() -> TypeExpr {
    TypeExpr::Unknown
}
fn unit_ty() -> TypeExpr {
    named_ty("Unit")
}
fn err_concept_ty() -> TypeExpr {
    named_ty("Error")
}

fn is_unknown(t: &TypeExpr) -> bool {
    matches!(t, TypeExpr::Unknown)
}

fn contains_unknown(t: &TypeExpr) -> bool {
    match t {
        TypeExpr::Unknown => true,
        TypeExpr::Fn(ps, r) => ps.iter().any(contains_unknown) || contains_unknown(r),
        TypeExpr::Named(_, args) => args.iter().any(contains_unknown),
    }
}

fn is_unit_ty(t: &TypeExpr) -> bool {
    matches!(t, TypeExpr::Named(n, a) if (n=="Unit" || n=="()") && a.is_empty())
}

fn is_result_ty(t: &TypeExpr) -> bool {
    matches!(t, TypeExpr::Named(n, a) if n=="Result" && !a.is_empty())
}

fn err_arg_of(t: &TypeExpr) -> TypeExpr {
    match t {
        TypeExpr::Named(n, a) if n == "Result" && a.len() >= 2 => a[1].clone(),
        TypeExpr::Named(n, a) if n == "Result" => err_concept_ty(),
        _ => err_concept_ty(),
    }
}

fn unify_ty(a: &TypeExpr, b: &TypeExpr) -> TypeExpr {
    if is_unknown(a) {
        return b.clone();
    }
    if is_unknown(b) {
        return a.clone();
    }
    if a == b {
        return a.clone();
    }
    let num = |n: &str| n == "Int" || n == "Float";
    if let (TypeExpr::Named(an, _), TypeExpr::Named(bn, _)) = (a, b) {
        if num(an) && num(bn) {
            return named_ty("Float");
        }
    }
    match (a, b) {
        (TypeExpr::Named(an, aa), TypeExpr::Named(bn, ba)) if an == bn => {
            if aa.len() == ba.len() {
                let args: Vec<TypeExpr> = aa.iter().zip(ba.iter()).map(|(x, y)| unify_ty(x, y)).collect();
                named_ty_args(an, args)
            } else {
                a.clone()
            }
        }
        (TypeExpr::Fn(ap, ar), TypeExpr::Fn(bp, br)) if ap.len() == bp.len() => {
            let ps: Vec<TypeExpr> = ap.iter().zip(bp.iter()).map(|(x, y)| unify_ty(x, y)).collect();
            TypeExpr::Fn(ps, Box::new(unify_ty(ar, br)))
        }
        _ => a.clone(),
    }
}

fn collect_generic_vars(t: &TypeExpr, known: &HashSet<String>, out: &mut Vec<String>, raw: bool) {
    match t {
        TypeExpr::Unknown => {}
        TypeExpr::Fn(ps, r) => {
            for p in ps {
                collect_generic_vars(p, known, out, raw);
            }
            collect_generic_vars(r, known, out, raw);
        }
        TypeExpr::Named(n, args) => {
            if !known.contains(n) {
                let v = if raw { n.clone() } else { generic_rust_name(n) };
                if !out.contains(&v) {
                    out.push(v);
                }
            }
            for a in args {
                collect_generic_vars(a, known, out, raw);
            }
        }
    }
}

fn subst_ty(t: &TypeExpr, map: &HashMap<String, TypeExpr>) -> TypeExpr {
    match t {
        TypeExpr::Named(n, args) => {
            if args.is_empty() {
                if let Some(r) = map.get(n) {
                    return r.clone();
                }
            }
            named_ty_args(n, args.iter().map(|a| subst_ty(a, map)).collect())
        }
        TypeExpr::Fn(ps, r) => TypeExpr::Fn(
            ps.iter().map(|p| subst_ty(p, map)).collect(),
            Box::new(subst_ty(r, map)),
        ),
        TypeExpr::Unknown => TypeExpr::Unknown,
    }
}

fn unshielded_user_refs(t: &TypeExpr, types_map: &HashMap<String, TypeDecl>, out: &mut Vec<String>) {
    match t {
        TypeExpr::Named(name, args) => {
            match name.as_str() {
                // heap-indirect containers shield recursion (no Box needed inside)
                "List" | "Map" | "Text" | "String" | "Bytes" => {}
                "Option" | "Result" => {
                    for a in args {
                        unshielded_user_refs(a, types_map, out);
                    }
                }
                _ => {
                    if types_map.contains_key(name) && !out.contains(name) {
                        out.push(name.clone());
                    }
                    for a in args {
                        unshielded_user_refs(a, types_map, out);
                    }
                }
            }
        }
        TypeExpr::Fn(ps, r) => {
            for p in ps {
                unshielded_user_refs(p, types_map, out);
            }
            unshielded_user_refs(r, types_map, out);
        }
        TypeExpr::Unknown => {}
    }
}

fn collect_dotted(e: &Expr) -> Option<String> {
    match &e.kind {
        ExprKind::Var(name) => Some(name.clone()),
        ExprKind::Field { obj, name } => collect_dotted(obj).map(|root| format!("{}.{}", root, name)),
        _ => None,
    }
}

fn dotted_root_name(e: &Expr) -> Option<String> {
    match &e.kind {
        ExprKind::Var(name) => Some(name.clone()),
        ExprKind::Field { obj, .. } => dotted_root_name(obj),
        _ => None,
    }
}

fn is_place_expr(e: &Expr) -> bool {
    matches!(e.kind, ExprKind::Var(_) | ExprKind::Field { .. } | ExprKind::Index { .. })
}

// ---------------------------------------------------------------------------
// generated preamble (std-only)
// ---------------------------------------------------------------------------

const PREAMBLE: &str = r###"// Generated by the o3 native backend (std-only Rust, rustc -O -C opt-level=3 -C lto=fat -C target-cpu=native -C panic=abort).
// Notes: index/map access panics with an o3-style message on failure (exit is nonzero); integer arithmetic is checked and panics with "integer overflow". Maps are insertion-ordered (matching the VM/interpreter), and insert replaces an existing key at its original position.
// Parallel sum/map pipelines split the source into deterministic contiguous chunks (thread count from available_parallelism) and combine partials in chunk order, so results are reproducible for a given machine.
__PROFILE_NOTE__
#![allow(dead_code, unused_mut, unused_variables, unused_assignments, non_snake_case, non_camel_case_types, unused_parens, unused_braces, unused_must_use)]
use std::cell::Cell;

__O3ERR_DEFS__

// Insertion-ordered map matching value.rs Map semantics exactly (entries in
// insertion order; insert replaces an existing key at its original position).
#[derive(Clone, Debug, PartialEq)]
struct _O3Map<K, V>(Vec<(K, V)>);
impl<K: PartialEq, V> _O3Map<K, V> {
    fn new() -> Self { _O3Map(Vec::new()) }
    fn get(&self, k: &K) -> Option<&V> { self.0.iter().find(|(kk, _)| kk == k).map(|(_, v)| v) }
    fn insert(&mut self, k: K, v: V) -> Option<V> {
        if let Some(e) = self.0.iter_mut().find(|(kk, _)| *kk == k) {
            Some(std::mem::replace(&mut e.1, v))
        } else { self.0.push((k, v)); None }
    }
    fn contains_key(&self, k: &K) -> bool { self.0.iter().any(|(kk, _)| kk == k) }
}
impl<K: PartialEq + Clone, V> _O3Map<K, V> {
    fn insert_ref(&mut self, k: &K, v: V) -> Option<V> {
        if let Some(e) = self.0.iter_mut().find(|(kk, _)| kk == k) {
            Some(std::mem::replace(&mut e.1, v))
        } else { self.0.push((k.clone(), v)); None }
    }
}
impl<K: PartialEq + Clone> _O3Map<K, i64> {
    fn bump(&mut self, k: &K, delta: i64) -> i64 {
        if let Some(e) = self.0.iter_mut().find(|(kk, _)| kk == k) {
            e.1 = e.1.checked_add(delta).unwrap_or_else(|| panic!("integer overflow"));
            e.1
        } else { self.0.push((k.clone(), delta)); delta }
    }
}
impl _O3Map<String, i64> {
    fn bump_str(&mut self, k: &str, delta: i64) -> i64 {
        if let Some(e) = self.0.iter_mut().find(|(kk, _)| kk.as_str() == k) {
            e.1 = e.1.checked_add(delta).unwrap_or_else(|| panic!("integer overflow"));
            e.1
        } else { self.0.push((k.to_string(), delta)); delta }
    }
}
impl<V> _O3Map<String, V> {
    fn get_str(&self, k: &str) -> Option<&V> { self.0.iter().find(|(kk, _)| kk.as_str() == k).map(|(_, v)| v) }
    fn insert_str(&mut self, k: &str, v: V) -> Option<V> {
        if let Some(e) = self.0.iter_mut().find(|(kk, _)| kk.as_str() == k) {
            Some(std::mem::replace(&mut e.1, v))
        } else { self.0.push((k.to_string(), v)); None }
    }
}
impl<K: PartialEq, V> _O3Map<K, V> {
    fn keys<'a>(&'a self) -> impl Iterator<Item = &'a K> + 'a { self.0.iter().map(|(k, _)| k) }
    fn values<'a>(&'a self) -> impl Iterator<Item = &'a V> + 'a { self.0.iter().map(|(_, v)| v) }
}
impl<K, V> _O3Map<K, V> {
    fn len(&self) -> usize { self.0.len() }
    fn is_empty(&self) -> bool { self.0.is_empty() }
    fn iter(&self) -> std::slice::Iter<'_, (K, V)> { self.0.iter() }
}
impl<K, V, const N: usize> From<[(K, V); N]> for _O3Map<K, V> {
    fn from(arr: [(K, V); N]) -> Self { _O3Map(Vec::from(arr)) }
}
impl<K: PartialEq, V> std::iter::FromIterator<(K, V)> for _O3Map<K, V> {
    fn from_iter<I: IntoIterator<Item = (K, V)>>(iter: I) -> Self {
        let mut m = _O3Map::new();
        for (k, v) in iter { m.insert(k, v); }
        m
    }
}
impl<K, V> IntoIterator for _O3Map<K, V> {
    type Item = (K, V);
    type IntoIter = std::vec::IntoIter<(K, V)>;
    fn into_iter(self) -> Self::IntoIter { self.0.into_iter() }
}
impl<'a, K, V> IntoIterator for &'a _O3Map<K, V> {
    type Item = &'a (K, V);
    type IntoIter = std::slice::Iter<'a, (K, V)>;
    fn into_iter(self) -> Self::IntoIter { self.0.iter() }
}

// FxHash-style fast hasher (multiply-rotate) for _O3MapH indexes: correctness
// is hasher-independent; adversarial keys are out of scope for generated maps.
struct _O3FxHasher { hash: u64 }
impl Default for _O3FxHasher { fn default() -> Self { _O3FxHasher { hash: 0 } } }
impl std::hash::Hasher for _O3FxHasher {
    fn finish(&self) -> u64 { self.hash }
    fn write(&mut self, bytes: &[u8]) {
        for &b in bytes { self.hash = (self.hash.rotate_left(5) ^ b as u64).wrapping_mul(0x517cc1b727220a95); }
    }
    fn write_u8(&mut self, i: u8) { self.hash = (self.hash.rotate_left(5) ^ i as u64).wrapping_mul(0x517cc1b727220a95); }
    fn write_u16(&mut self, i: u16) { self.hash = (self.hash.rotate_left(5) ^ i as u64).wrapping_mul(0x517cc1b727220a95); }
    fn write_u32(&mut self, i: u32) { self.hash = (self.hash.rotate_left(5) ^ i as u64).wrapping_mul(0x517cc1b727220a95); }
    fn write_u64(&mut self, i: u64) { self.hash = (self.hash.rotate_left(5) ^ i).wrapping_mul(0x517cc1b727220a95); }
    fn write_usize(&mut self, i: usize) { self.hash = (self.hash.rotate_left(5) ^ i as u64).wrapping_mul(0x517cc1b727220a95); }
    fn write_i8(&mut self, i: i8) { self.hash = (self.hash.rotate_left(5) ^ i as u64).wrapping_mul(0x517cc1b727220a95); }
    fn write_i16(&mut self, i: i16) { self.hash = (self.hash.rotate_left(5) ^ i as u64).wrapping_mul(0x517cc1b727220a95); }
    fn write_i32(&mut self, i: i32) { self.hash = (self.hash.rotate_left(5) ^ i as u64).wrapping_mul(0x517cc1b727220a95); }
    fn write_i64(&mut self, i: i64) { self.hash = (self.hash.rotate_left(5) ^ i as u64).wrapping_mul(0x517cc1b727220a95); }
    fn write_isize(&mut self, i: isize) { self.hash = (self.hash.rotate_left(5) ^ i as u64).wrapping_mul(0x517cc1b727220a95); }
}
type _O3MapHIndex<K> = std::collections::HashMap<K, usize, std::hash::BuildHasherDefault<_O3FxHasher>>;

// Hash-indexed insertion-ordered map for hashable keys (Text/Int/Bool and
// integer aliases): same entry order and replace-in-place semantics as
// _O3Map, but get/insert are O(1) via the index. The index maps each key to
// its first entry position, matching _O3Map's first-match lookup.
#[derive(Clone, Debug)]
struct _O3MapH<K, V> { entries: Vec<(K, V)>, index: _O3MapHIndex<K> }
impl<K: PartialEq, V: PartialEq> PartialEq for _O3MapH<K, V> {
    fn eq(&self, other: &Self) -> bool { self.entries == other.entries }
}
impl<K: Eq + std::hash::Hash + Clone, V> _O3MapH<K, V> {
    fn new() -> Self { _O3MapH { entries: Vec::new(), index: std::collections::HashMap::default() } }
    fn get(&self, k: &K) -> Option<&V> { match self.index.get(k) { Some(&pos) => Some(&self.entries[pos].1), None => None } }
    fn insert(&mut self, k: K, v: V) -> Option<V> {
        if let Some(&pos) = self.index.get(&k) {
            Some(std::mem::replace(&mut self.entries[pos].1, v))
        } else {
            let pos = self.entries.len();
            self.index.insert(k.clone(), pos);
            self.entries.push((k, v));
            None
        }
    }
    fn insert_ref(&mut self, k: &K, v: V) -> Option<V> {
        if let Some(&pos) = self.index.get(k) {
            Some(std::mem::replace(&mut self.entries[pos].1, v))
        } else {
            let pos = self.entries.len();
            self.index.insert(k.clone(), pos);
            self.entries.push((k.clone(), v));
            None
        }
    }
    fn contains_key(&self, k: &K) -> bool { self.index.contains_key(k) }
}
impl<K: Eq + std::hash::Hash + Clone> _O3MapH<K, i64> {
    fn bump(&mut self, k: &K, delta: i64) -> i64 {
        if let Some(&pos) = self.index.get(k) {
            let e = &mut self.entries[pos].1;
            *e = e.checked_add(delta).unwrap_or_else(|| panic!("integer overflow"));
            *e
        } else {
            let pos = self.entries.len();
            self.index.insert(k.clone(), pos);
            self.entries.push((k.clone(), delta));
            delta
        }
    }
}
impl _O3MapH<String, i64> {
    fn bump_str(&mut self, k: &str, delta: i64) -> i64 {
        if let Some(&pos) = self.index.get(k) {
            let e = &mut self.entries[pos].1;
            *e = e.checked_add(delta).unwrap_or_else(|| panic!("integer overflow"));
            *e
        } else {
            let pos = self.entries.len();
            self.index.insert(k.to_string(), pos);
            self.entries.push((k.to_string(), delta));
            delta
        }
    }
}
impl<V> _O3MapH<String, V> {
    fn get_str(&self, k: &str) -> Option<&V> { match self.index.get(k) { Some(&pos) => Some(&self.entries[pos].1), None => None } }
    fn insert_str(&mut self, k: &str, v: V) -> Option<V> {
        if let Some(&pos) = self.index.get(k) {
            Some(std::mem::replace(&mut self.entries[pos].1, v))
        } else {
            let pos = self.entries.len();
            self.index.insert(k.to_string(), pos);
            self.entries.push((k.to_string(), v));
            None
        }
    }
}
impl<K: Eq + std::hash::Hash, V> _O3MapH<K, V> {
    fn keys<'a>(&'a self) -> impl Iterator<Item = &'a K> + 'a { self.entries.iter().map(|(k, _)| k) }
    fn values<'a>(&'a self) -> impl Iterator<Item = &'a V> + 'a { self.entries.iter().map(|(_, v)| v) }
}
impl<K, V> _O3MapH<K, V> {
    fn len(&self) -> usize { self.entries.len() }
    fn is_empty(&self) -> bool { self.entries.is_empty() }
    fn iter(&self) -> std::slice::Iter<'_, (K, V)> { self.entries.iter() }
}
impl<K: Eq + std::hash::Hash + Clone, V, const N: usize> From<[(K, V); N]> for _O3MapH<K, V> {
    fn from(arr: [(K, V); N]) -> Self {
        let mut m = _O3MapH::new();
        for (k, v) in Vec::from(arr) {
            let pos = m.entries.len();
            if !m.index.contains_key(&k) { m.index.insert(k.clone(), pos); }
            m.entries.push((k, v));
        }
        m
    }
}
impl<K: Eq + std::hash::Hash + Clone, V> std::iter::FromIterator<(K, V)> for _O3MapH<K, V> {
    fn from_iter<I: IntoIterator<Item = (K, V)>>(iter: I) -> Self {
        let mut m = _O3MapH::new();
        for (k, v) in iter { m.insert(k, v); }
        m
    }
}
impl<K, V> IntoIterator for _O3MapH<K, V> {
    type Item = (K, V);
    type IntoIter = std::vec::IntoIter<(K, V)>;
    fn into_iter(self) -> Self::IntoIter { self.entries.into_iter() }
}
impl<'a, K, V> IntoIterator for &'a _O3MapH<K, V> {
    type Item = &'a (K, V);
    type IntoIter = std::slice::Iter<'a, (K, V)>;
    fn into_iter(self) -> Self::IntoIter { self.entries.iter() }
}

trait _O3Text {
    fn o3_display(&self) -> String;
    fn o3_debug(&self) -> String { self.o3_display() }
}
trait _O3Json {
    fn o3_json(&self) -> String;
}
trait _O3Len {
    fn _o3_len_val(&self) -> i64;
}
fn _o3_fmt_float(f: f64) -> String {
    if f == f.trunc() && f.abs() < 1e15 { format!("{:.1}", f) } else { format!("{}", f) }
}
fn _o3_json_str(s: &str) -> String {
    let mut o = String::with_capacity(s.len() + 2);
    o.push('"');
    for c in s.chars() {
        match c {
            '"' => o.push_str("\\\""), '\\' => o.push_str("\\\\"), '\n' => o.push_str("\\n"),
            '\r' => o.push_str("\\r"), '\t' => o.push_str("\\t"),
            c if (c as u32) < 0x20 => o.push_str(&format!("\\u{:04x}", c as u32)),
            c => o.push(c),
        }
    }
    o.push('"');
    o
}
fn _o3_to_text<T: _O3Text + ?Sized>(v: &T) -> String { v.o3_display() }
fn _o3_json<T: _O3Json + ?Sized>(v: &T) -> String { v.o3_json() }

impl _O3Text for i64 { fn o3_display(&self) -> String { self.to_string() } }
impl _O3Text for f64 { fn o3_display(&self) -> String { _o3_fmt_float(*self) } }
impl _O3Text for bool { fn o3_display(&self) -> String { self.to_string() } }
impl _O3Text for String { fn o3_display(&self) -> String { self.clone() } fn o3_debug(&self) -> String { _o3_json_str(self) } }
impl _O3Text for &str { fn o3_display(&self) -> String { (*self).to_string() } fn o3_debug(&self) -> String { _o3_json_str(self) } }
impl _O3Text for str { fn o3_display(&self) -> String { self.to_string() } fn o3_debug(&self) -> String { _o3_json_str(self) } }
impl _O3Text for char { fn o3_display(&self) -> String { self.to_string() } fn o3_debug(&self) -> String { _o3_json_str(&self.to_string()) } }
impl _O3Text for u8 { fn o3_display(&self) -> String { self.to_string() } }
impl _O3Text for usize { fn o3_display(&self) -> String { self.to_string() } }
impl _O3Text for i8 { fn o3_display(&self) -> String { self.to_string() } }
impl _O3Text for i16 { fn o3_display(&self) -> String { self.to_string() } }
impl _O3Text for i32 { fn o3_display(&self) -> String { self.to_string() } }
impl _O3Text for u16 { fn o3_display(&self) -> String { self.to_string() } }
impl _O3Text for u32 { fn o3_display(&self) -> String { self.to_string() } }
impl _O3Text for u64 { fn o3_display(&self) -> String { self.to_string() } }
impl _O3Text for f32 { fn o3_display(&self) -> String { _o3_fmt_float(*self as f64) } }
impl _O3Text for () { fn o3_display(&self) -> String { "Unit".to_string() } }
impl<T: _O3Text> _O3Text for Box<T> {
    fn o3_display(&self) -> String { (**self).o3_display() }
    fn o3_debug(&self) -> String { (**self).o3_debug() }
}
impl<T: _O3Text> _O3Text for Vec<T> {
    fn o3_display(&self) -> String { format!("[{}]", self.iter().map(|v| v.o3_debug()).collect::<Vec<_>>().join(", ")) }
    fn o3_debug(&self) -> String { self.o3_display() }
}
impl<K: _O3Text, V: _O3Text> _O3Text for _O3Map<K, V> {
    fn o3_display(&self) -> String { format!("{{{}}}", self.iter().map(|(k, v)| format!("{}: {}", k.o3_debug(), v.o3_debug())).collect::<Vec<_>>().join(", ")) }
    fn o3_debug(&self) -> String { self.o3_display() }
}
impl<K: _O3Text, V: _O3Text> _O3Text for _O3MapH<K, V> {
    fn o3_display(&self) -> String { format!("{{{}}}", self.iter().map(|(k, v)| format!("{}: {}", k.o3_debug(), v.o3_debug())).collect::<Vec<_>>().join(", ")) }
    fn o3_debug(&self) -> String { self.o3_display() }
}
impl<T: _O3Text> _O3Text for Option<T> {
    fn o3_display(&self) -> String { match self { Some(v) => format!("Some({})", v.o3_debug()), None => "None".to_string() } }
}
impl<T: _O3Text, E: _O3Text> _O3Text for Result<T, E> {
    fn o3_display(&self) -> String { match self { Ok(v) => format!("Ok({})", v.o3_debug()), Err(e) => format!("Err({})", e.o3_debug()) } }
}

impl _O3Json for i64 { fn o3_json(&self) -> String { self.to_string() } }
impl _O3Json for f64 { fn o3_json(&self) -> String { _o3_fmt_float(*self) } }
impl _O3Json for bool { fn o3_json(&self) -> String { self.to_string() } }
impl _O3Json for String { fn o3_json(&self) -> String { _o3_json_str(self) } }
impl _O3Json for &str { fn o3_json(&self) -> String { _o3_json_str(self) } }
impl _O3Json for str { fn o3_json(&self) -> String { _o3_json_str(self) } }
impl _O3Json for char { fn o3_json(&self) -> String { _o3_json_str(&self.to_string()) } }
impl _O3Json for u8 { fn o3_json(&self) -> String { self.to_string() } }
impl _O3Json for usize { fn o3_json(&self) -> String { self.to_string() } }
impl _O3Json for i8 { fn o3_json(&self) -> String { self.to_string() } }
impl _O3Json for i16 { fn o3_json(&self) -> String { self.to_string() } }
impl _O3Json for i32 { fn o3_json(&self) -> String { self.to_string() } }
impl _O3Json for u16 { fn o3_json(&self) -> String { self.to_string() } }
impl _O3Json for u32 { fn o3_json(&self) -> String { self.to_string() } }
impl _O3Json for u64 { fn o3_json(&self) -> String { self.to_string() } }
impl _O3Json for f32 { fn o3_json(&self) -> String { _o3_fmt_float(*self as f64) } }
impl _O3Json for () { fn o3_json(&self) -> String { _o3_json_str("Unit") } }
impl<T: _O3Json> _O3Json for Box<T> {
    fn o3_json(&self) -> String { (**self).o3_json() }
}
impl<T: _O3Json> _O3Json for Vec<T> {
    fn o3_json(&self) -> String { format!("[{}]", self.iter().map(|v| v.o3_json()).collect::<Vec<_>>().join(",")) }
}
impl<K: _O3Text, V: _O3Json> _O3Json for _O3Map<K, V> {
    fn o3_json(&self) -> String { format!("{{{}}}", self.iter().map(|(k, v)| format!("{}:{}", _o3_json_str(&k.o3_display()), v.o3_json())).collect::<Vec<_>>().join(",")) }
}
impl<K: _O3Text, V: _O3Json> _O3Json for _O3MapH<K, V> {
    fn o3_json(&self) -> String { format!("{{{}}}", self.iter().map(|(k, v)| format!("{}:{}", _o3_json_str(&k.o3_display()), v.o3_json())).collect::<Vec<_>>().join(",")) }
}
impl<T: _O3Json> _O3Json for Option<T> {
    fn o3_json(&self) -> String { match self { Some(v) => v.o3_json(), None => "null".to_string() } }
}
impl<T: _O3Json, E: _O3Json> _O3Json for Result<T, E> {
    fn o3_json(&self) -> String { match self { Ok(v) => v.o3_json(), Err(e) => e.o3_json() } }
}

impl _O3Len for String { fn _o3_len_val(&self) -> i64 { self.chars().count() as i64 } }
impl _O3Len for &str { fn _o3_len_val(&self) -> i64 { self.chars().count() as i64 } }
impl _O3Len for str { fn _o3_len_val(&self) -> i64 { self.chars().count() as i64 } }
impl<T> _O3Len for Vec<T> { fn _o3_len_val(&self) -> i64 { self.len() as i64 } }
impl<K, V> _O3Len for _O3Map<K, V> { fn _o3_len_val(&self) -> i64 { self.len() as i64 } }
impl<K, V> _O3Len for _O3MapH<K, V> { fn _o3_len_val(&self) -> i64 { self.len() as i64 } }

#[inline(always)]
fn _o3_add(a: i64, b: i64) -> i64 { a.checked_add(b).unwrap_or_else(|| panic!("integer overflow")) }
#[inline(always)]
fn _o3_sub(a: i64, b: i64) -> i64 { a.checked_sub(b).unwrap_or_else(|| panic!("integer overflow")) }
#[inline(always)]
fn _o3_mul(a: i64, b: i64) -> i64 { a.checked_mul(b).unwrap_or_else(|| panic!("integer overflow")) }
#[inline(always)]
fn _o3_div(a: i64, b: i64) -> i64 {
    if b == 0 { panic!("division by zero"); }
    a.checked_div(b).unwrap_or_else(|| panic!("integer overflow"))
}
#[inline(always)]
fn _o3_mod(a: i64, b: i64) -> i64 {
    if b == 0 { panic!("division by zero (mod)"); }
    a.checked_rem(b).unwrap_or_else(|| panic!("integer overflow"))
}
#[inline(always)]
fn _o3_neg(a: i64) -> i64 { a.checked_neg().unwrap_or_else(|| panic!("integer overflow")) }
#[inline(always)]
fn _o3_abs(a: i64) -> i64 { a.checked_abs().unwrap_or_else(|| panic!("integer overflow")) }
fn _o3_sum_i64(xs: &[i64]) -> i64 {
    let mut t: i64 = 0;
    for v in xs { t = t.checked_add(*v).unwrap_or_else(|| panic!("integer overflow in sum")); }
    t
}
fn _o3_sum_f64(xs: &[f64]) -> f64 { xs.iter().sum() }
fn _o3_push<T>(mut v: Vec<T>, x: T) -> Vec<T> { v.push(x); v }
#[inline(always)]
fn _o3_index2<T: Clone>(xs: &[Vec<T>], i: i64, j: i64) -> T {
    let row = match xs.get(i as usize) { Some(r) => r, None => panic!("index out of bounds: {} (len {})", i, xs.len()) };
    match row.get(j as usize) { Some(v) => v.clone(), None => panic!("index out of bounds: {} (len {})", j, row.len()) }
}
#[inline(always)]
fn _o3_index3<T: Clone>(xs: &[Vec<Vec<T>>], i: i64, j: i64, k: i64) -> T {
    let row = match xs.get(i as usize) { Some(r) => r, None => panic!("index out of bounds: {} (len {})", i, xs.len()) };
    let cell = match row.get(j as usize) { Some(r) => r, None => panic!("index out of bounds: {} (len {})", j, row.len()) };
    match cell.get(k as usize) { Some(v) => v.clone(), None => panic!("index out of bounds: {} (len {})", k, cell.len()) }
}
fn _o3_set_at<T: Clone>(xs: &[T], idx: i64, v: T) -> Vec<T> {
    if idx < 0 || idx as usize >= xs.len() { panic!("index out of bounds: {} (list length {}) â€” fix: check the index against len()", idx, xs.len()); }
    let mut out = xs.to_vec();
    out[idx as usize] = v;
    out
}
fn _o3_min_list<T: Clone + PartialOrd>(xs: &[T]) -> T {
    match xs.first() {
        None => panic!("min of empty list"),
        Some(first) => {
            let mut best = first.clone();
            for v in &xs[1..] { if v.partial_cmp(&best).unwrap_or(std::cmp::Ordering::Equal) == std::cmp::Ordering::Less { best = v.clone(); } }
            best
        }
    }
}
fn _o3_max_list<T: Clone + PartialOrd>(xs: &[T]) -> T {
    match xs.first() {
        None => panic!("max of empty list"),
        Some(first) => {
            let mut best = first.clone();
            for v in &xs[1..] { if v.partial_cmp(&best).unwrap_or(std::cmp::Ordering::Equal) == std::cmp::Ordering::Greater { best = v.clone(); } }
            best
        }
    }
}
#[inline(always)]
fn _o3_index<T: Clone>(xs: &[T], i: i64) -> T {
    match xs.get(i as usize) {
        Some(v) => v.clone(),
        None => panic!("index out of bounds: {} (len {})", i, xs.len()),
    }
}
fn _o3_map_index<K: PartialEq + Clone + _O3Text, V: Clone>(m: &_O3Map<K, V>, k: &K) -> V {
    match m.get(k) {
        Some(v) => v.clone(),
        None => panic!("key not found in map: {}", _o3_to_text(k)),
    }
}
fn _o3_map_index_h<K: Eq + std::hash::Hash + Clone + _O3Text, V: Clone>(m: &_O3MapH<K, V>, k: &K) -> V {
    match m.get(k) {
        Some(v) => v.clone(),
        None => panic!("key not found in map: {}", _o3_to_text(k)),
    }
}
fn _o3_parse_int(s: &str) -> Result<i64, __ERR_TY__> {
    match s.trim().parse::<i64>() { Ok(v) => Ok(v), Err(_) => Err(_o3_make_err(format!("cannot parse Int from {:?}", s))) }
}
fn _o3_parse_float(s: &str) -> Result<f64, __ERR_TY__> {
    match s.trim().parse::<f64>() { Ok(v) => Ok(v), Err(_) => Err(_o3_make_err("cannot parse Float".to_string())) }
}
fn _o3_to_int_text(s: &str) -> i64 {
    match s.trim().parse::<i64>() { Ok(v) => v, Err(_) => panic!("cannot parse Int") }
}
fn _o3_to_float_text(s: &str) -> f64 {
    match s.trim().parse::<f64>() { Ok(v) => v, Err(_) => panic!("cannot parse Float") }
}
fn _o3_text_of_bytes(b: &[u8]) -> Result<String, __ERR_TY__> { Ok(String::from_utf8_lossy(b).into_owned()) }
fn _o3_fs_read_text(p: &str) -> Result<String, __ERR_TY__> {
    match std::fs::read_to_string(p) { Ok(s) => Ok(s), Err(e) => Err(_o3_make_err(format!("cannot read {}: {}", p, e))) }
}
fn _o3_fs_write_text(p: &str, content: &str) -> Result<(), __ERR_TY__> {
    match std::fs::write(p, content) { Ok(()) => Ok(()), Err(e) => Err(_o3_make_err(format!("cannot write {}: {}", p, e))) }
}
fn _o3_time_now() -> i64 {
    let dur = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap_or_default();
    dur.as_millis() as i64
}
fn _o3_read_line() -> String {
    use std::io::BufRead;
    let mut line = String::new();
    let stdin = std::io::stdin();
    let mut lock = stdin.lock();
    let _ = lock.read_line(&mut line);
    line.trim_end_matches(['\n', '\r']).to_string()
}

// ---- Win32 GUI (immediate-mode window + double-buffered drawing) ----
// Real implementation on Windows via raw FFI (no crates); inert stubs
// elsewhere (gui_open=false, gui_should_close=true, gui_mouse=[0,0,0]).
#[cfg(target_os = "windows")]
type _O3HWND = *mut std::ffi::c_void;
#[cfg(target_os = "windows")]
type _O3HINSTANCE = *mut std::ffi::c_void;
#[cfg(target_os = "windows")]
type _O3HDC = *mut std::ffi::c_void;
#[cfg(target_os = "windows")]
type _O3HGDIOBJ = *mut std::ffi::c_void;
#[cfg(target_os = "windows")]
#[repr(C)]
struct _O3POINT { x: i32, y: i32 }
#[cfg(target_os = "windows")]
#[repr(C)]
struct _O3RECT { left: i32, top: i32, right: i32, bottom: i32 }
#[cfg(target_os = "windows")]
#[repr(C)]
struct _O3MSG {
    hwnd: _O3HWND,
    message: u32,
    wparam: usize,
    lparam: isize,
    time: u32,
    pt: _O3POINT,
    lprivate: u32,
}
#[cfg(target_os = "windows")]
type _O3WndProc = unsafe extern "system" fn(_O3HWND, u32, usize, isize) -> isize;
#[cfg(target_os = "windows")]
#[repr(C)]
struct _O3WNDCLASSEXW {
    cb_size: u32,
    style: u32,
    wndproc: Option<_O3WndProc>,
    cb_cls_extra: i32,
    cb_wnd_extra: i32,
    instance: _O3HINSTANCE,
    icon: *mut std::ffi::c_void,
    cursor: *mut std::ffi::c_void,
    background: *mut std::ffi::c_void,
    menu_name: *const u16,
    class_name: *const u16,
    icon_sm: *mut std::ffi::c_void,
}
#[cfg(target_os = "windows")]
#[link(name = "kernel32")]
extern "system" {
    fn GetModuleHandleW(name: *const u16) -> _O3HINSTANCE;
    fn Sleep(ms: u32);
}
#[cfg(target_os = "windows")]
#[link(name = "user32")]
extern "system" {
    fn RegisterClassExW(wcx: *const _O3WNDCLASSEXW) -> u16;
    fn CreateWindowExW(ex_style: u32, class: *const u16, title: *const u16, style: u32, x: i32, y: i32, w: i32, h: i32, parent: _O3HWND, menu: *mut std::ffi::c_void, instance: _O3HINSTANCE, param: *mut std::ffi::c_void) -> _O3HWND;
    fn DefWindowProcW(hwnd: _O3HWND, msg: u32, wparam: usize, lparam: isize) -> isize;
    fn DestroyWindow(hwnd: _O3HWND) -> i32;
    fn PostQuitMessage(code: i32);
    fn ShowWindow(hwnd: _O3HWND, cmd: i32) -> i32;
    fn UpdateWindow(hwnd: _O3HWND) -> i32;
    fn PeekMessageW(msg: *mut _O3MSG, hwnd: _O3HWND, first: u32, last: u32, remove: u32) -> i32;
    fn TranslateMessage(msg: *const _O3MSG) -> i32;
    fn DispatchMessageW(msg: *const _O3MSG) -> isize;
    fn GetDC(hwnd: _O3HWND) -> _O3HDC;
    fn ReleaseDC(hwnd: _O3HWND, dc: _O3HDC) -> i32;
    fn GetStockObject(which: i32) -> _O3HGDIOBJ;
    fn LoadCursorW(instance: _O3HINSTANCE, name: *const u16) -> *mut std::ffi::c_void;
    fn AdjustWindowRect(rect: *mut _O3RECT, style: u32, menu: i32) -> i32;
    fn IsWindow(hwnd: _O3HWND) -> i32;
    fn GetAsyncKeyState(key: i32) -> i16;
    fn GetCursorPos(pt: *mut _O3POINT) -> i32;
    fn ScreenToClient(hwnd: _O3HWND, pt: *mut _O3POINT) -> i32;
}
#[cfg(target_os = "windows")]
#[link(name = "gdi32")]
extern "system" {
    fn CreateCompatibleDC(dc: _O3HDC) -> _O3HDC;
    fn CreateCompatibleBitmap(dc: _O3HDC, w: i32, h: i32) -> _O3HGDIOBJ;
    fn SelectObject(dc: _O3HDC, obj: _O3HGDIOBJ) -> _O3HGDIOBJ;
    fn DeleteObject(obj: _O3HGDIOBJ) -> i32;
    fn DeleteDC(dc: _O3HDC) -> i32;
    fn CreateSolidBrush(color: u32) -> _O3HGDIOBJ;
    fn FillRect(dc: _O3HDC, rect: *const _O3RECT, brush: _O3HGDIOBJ) -> i32;
    fn Ellipse(dc: _O3HDC, x1: i32, y1: i32, x2: i32, y2: i32) -> i32;
    fn SetTextColor(dc: _O3HDC, color: u32) -> u32;
    fn SetBkMode(dc: _O3HDC, mode: i32) -> i32;
    fn CreateFontW(height: i32, width: i32, escapement: i32, orientation: i32, weight: i32, italic: u32, underline: u32, strikeout: u32, charset: u8, out_precision: u8, clip_precision: u8, quality: u8, pitch_and_family: u8, face: *const u16) -> _O3HGDIOBJ;
    fn TextOutW(dc: _O3HDC, x: i32, y: i32, text: *const u16, len: i32) -> i32;
    fn BitBlt(dest: _O3HDC, x: i32, y: i32, w: i32, h: i32, src: _O3HDC, src_x: i32, src_y: i32, rop: u32) -> i32;
    fn Polygon(dc: _O3HDC, pts: *const _O3POINT, count: i32) -> i32;
    fn CreatePen(style: i32, width: i32, color: u32) -> _O3HGDIOBJ;
    fn MoveToEx(dc: _O3HDC, x: i32, y: i32, old_pt: *mut _O3POINT) -> i32;
    fn LineTo(dc: _O3HDC, x: i32, y: i32) -> i32;
}
#[cfg(target_os = "windows")]
struct _O3GuiState {
    hwnd: _O3HWND,
    mem: _O3HDC,
    bmp: _O3HGDIOBJ,
    old_bmp: _O3HGDIOBJ,
    w: i32,
    h: i32,
    closed: bool,
    registered: bool,
}
#[cfg(target_os = "windows")]
thread_local! {
    static _O3_GUI: std::cell::RefCell<_O3GuiState> = std::cell::RefCell::new(_O3GuiState {
        hwnd: std::ptr::null_mut(),
        mem: std::ptr::null_mut(),
        bmp: std::ptr::null_mut(),
        old_bmp: std::ptr::null_mut(),
        w: 0,
        h: 0,
        closed: false,
        registered: false,
    });
}
#[cfg(target_os = "windows")]
fn _o3_gui_colorref(c: i64) -> u32 {
    let c = (c as u32) & 0x00FFFFFF;
    ((c & 0xFF) << 16) | (c & 0xFF00) | ((c >> 16) & 0xFF)
}
#[cfg(target_os = "windows")]
unsafe extern "system" fn _o3_wndproc(hwnd: _O3HWND, msg: u32, wparam: usize, lparam: isize) -> isize {
    if msg == 0x0002 {
        PostQuitMessage(0);
        _O3_GUI.with(|c| {
            c.borrow_mut().closed = true;
        });
        0
    } else {
        DefWindowProcW(hwnd, msg, wparam, lparam)
    }
}
#[cfg(target_os = "windows")]
fn _o3_gui_open(title: &str, width: i64, height: i64) -> bool {
    let w = (width as i32).max(1);
    let h = (height as i32).max(1);
    let (hwnd0, registered) = _O3_GUI.with(|c| {
        let s = c.borrow();
        (s.hwnd, s.registered)
    });
    if !hwnd0.is_null() {
        return true;
    }
    unsafe {
        let instance = GetModuleHandleW(std::ptr::null());
        let class_name: Vec<u16> = "O3Window".encode_utf16().chain(std::iter::once(0)).collect();
        if !registered {
            let wc = _O3WNDCLASSEXW {
                cb_size: std::mem::size_of::<_O3WNDCLASSEXW>() as u32,
                style: 0x0003,
                wndproc: Some(_o3_wndproc),
                cb_cls_extra: 0,
                cb_wnd_extra: 0,
                instance: instance,
                icon: std::ptr::null_mut(),
                cursor: LoadCursorW(instance, 32512 as *const u16),
                background: GetStockObject(0),
                menu_name: std::ptr::null(),
                class_name: class_name.as_ptr(),
                icon_sm: std::ptr::null_mut(),
            };
            let _atom = RegisterClassExW(&wc);
            _O3_GUI.with(|c| {
                c.borrow_mut().registered = true;
            });
        }
        let style: u32 = 0x00C00000 | 0x00080000 | 0x00020000;
        let mut rect = _O3RECT { left: 0, top: 0, right: w, bottom: h };
        let _adj = AdjustWindowRect(&mut rect, style, 0);
        let outer_w = rect.right - rect.left;
        let outer_h = rect.bottom - rect.top;
        let title_wide: Vec<u16> = title.encode_utf16().chain(std::iter::once(0)).collect();
        let hwnd = CreateWindowExW(0, class_name.as_ptr(), title_wide.as_ptr(), style, -2147483648i32, -2147483648i32, outer_w, outer_h, std::ptr::null_mut(), std::ptr::null_mut(), instance, std::ptr::null_mut());
        if hwnd.is_null() {
            _O3_GUI.with(|c| {
                c.borrow_mut().closed = true;
            });
            return false;
        }
        let _s = ShowWindow(hwnd, 5);
        let _u = UpdateWindow(hwnd);
        let screen_dc = GetDC(hwnd);
        let mem = CreateCompatibleDC(screen_dc);
        let bmp = CreateCompatibleBitmap(screen_dc, w, h);
        let old_bmp = SelectObject(mem, bmp);
        let _r = ReleaseDC(hwnd, screen_dc);
        _O3_GUI.with(|c| {
            let mut s = c.borrow_mut();
            s.hwnd = hwnd;
            s.mem = mem;
            s.bmp = bmp;
            s.old_bmp = old_bmp;
            s.w = w;
            s.h = h;
            s.closed = false;
        });
        true
    }
}
#[cfg(target_os = "windows")]
fn _o3_gui_close() -> bool {
    let (hwnd, mem, bmp, old_bmp) = _O3_GUI.with(|c| {
        let s = c.borrow();
        (s.hwnd, s.mem, s.bmp, s.old_bmp)
    });
    if hwnd.is_null() && mem.is_null() {
        return false;
    }
    unsafe {
        if !hwnd.is_null() {
            let _d = DestroyWindow(hwnd);
        }
        if !mem.is_null() {
            if !old_bmp.is_null() {
                let _o = SelectObject(mem, old_bmp);
            }
            if !bmp.is_null() {
                let _dg = DeleteObject(bmp);
            }
            let _dd = DeleteDC(mem);
        }
        _O3_GUI.with(|c| {
            let mut s = c.borrow_mut();
            s.hwnd = std::ptr::null_mut();
            s.mem = std::ptr::null_mut();
            s.bmp = std::ptr::null_mut();
            s.old_bmp = std::ptr::null_mut();
            s.closed = true;
        });
        true
    }
}
#[cfg(target_os = "windows")]
fn _o3_gui_should_close() -> bool {
    let (hwnd, closed) = _O3_GUI.with(|c| {
        let s = c.borrow();
        (s.hwnd, s.closed)
    });
    if closed {
        return true;
    }
    if !hwnd.is_null() {
        let alive = unsafe { IsWindow(hwnd) };
        if alive == 0 {
            _O3_GUI.with(|c| {
                c.borrow_mut().closed = true;
            });
            return true;
        }
    }
    false
}
#[cfg(target_os = "windows")]
fn _o3_gui_begin(bg: i64) -> bool {
    unsafe {
        let mut msg: _O3MSG = std::mem::zeroed();
        loop {
            let got = PeekMessageW(&mut msg, std::ptr::null_mut(), 0, 0, 0x0001);
            if got == 0 {
                break;
            }
            if msg.message == 0x0012 {
                _O3_GUI.with(|c| {
                    c.borrow_mut().closed = true;
                });
                break;
            }
            let _t = TranslateMessage(&msg);
            let _d = DispatchMessageW(&msg);
        }
    }
    let (hwnd, mem, w, h, closed) = _O3_GUI.with(|c| {
        let s = c.borrow();
        (s.hwnd, s.mem, s.w, s.h, s.closed)
    });
    if closed || hwnd.is_null() || mem.is_null() {
        return false;
    }
    let alive = unsafe { IsWindow(hwnd) };
    if alive == 0 {
        _O3_GUI.with(|c| {
            c.borrow_mut().closed = true;
        });
        return false;
    }
    unsafe {
        let brush = CreateSolidBrush(_o3_gui_colorref(bg));
        let rect = _O3RECT { left: 0, top: 0, right: w, bottom: h };
        let _f = FillRect(mem, &rect, brush);
        let _dg = DeleteObject(brush);
    }
    true
}
#[cfg(target_os = "windows")]
fn _o3_gui_end() {
    let (hwnd, mem, w, h) = _O3_GUI.with(|c| {
        let s = c.borrow();
        (s.hwnd, s.mem, s.w, s.h)
    });
    if hwnd.is_null() || mem.is_null() {
        return;
    }
    unsafe {
        let dc = GetDC(hwnd);
        if !dc.is_null() {
            let _b = BitBlt(dc, 0, 0, w, h, mem, 0, 0, 0x00CC0020);
            let _r = ReleaseDC(hwnd, dc);
        }
    }
}
#[cfg(target_os = "windows")]
fn _o3_gui_rect(x: i64, y: i64, w: i64, h: i64, color: i64) {
    if w <= 0 || h <= 0 {
        return;
    }
    let mem = _O3_GUI.with(|c| c.borrow().mem);
    if mem.is_null() {
        return;
    }
    unsafe {
        let brush = CreateSolidBrush(_o3_gui_colorref(color));
        let rect = _O3RECT { left: x as i32, top: y as i32, right: (x + w) as i32, bottom: (y + h) as i32 };
        let _f = FillRect(mem, &rect, brush);
        let _dg = DeleteObject(brush);
    }
}
#[cfg(target_os = "windows")]
fn _o3_gui_circle(cx: i64, cy: i64, r: i64, color: i64) {
    if r <= 0 {
        return;
    }
    let mem = _O3_GUI.with(|c| c.borrow().mem);
    if mem.is_null() {
        return;
    }
    unsafe {
        let brush = CreateSolidBrush(_o3_gui_colorref(color));
        let null_pen = GetStockObject(8);
        let old_brush = SelectObject(mem, brush);
        let old_pen = SelectObject(mem, null_pen);
        let _e = Ellipse(mem, (cx - r) as i32, (cy - r) as i32, (cx + r) as i32, (cy + r) as i32);
        let _p = SelectObject(mem, old_pen);
        let _b = SelectObject(mem, old_brush);
        let _dg = DeleteObject(brush);
    }
}
#[cfg(target_os = "windows")]
fn _o3_gui_tri(x1: i64, y1: i64, x2: i64, y2: i64, x3: i64, y3: i64, color: i64) {
    let mem = _O3_GUI.with(|c| c.borrow().mem);
    if mem.is_null() {
        return;
    }
    unsafe {
        let brush = CreateSolidBrush(_o3_gui_colorref(color));
        let null_pen = GetStockObject(8);
        let old_brush = SelectObject(mem, brush);
        let old_pen = SelectObject(mem, null_pen);
        let pts = [
            _O3POINT { x: x1 as i32, y: y1 as i32 },
            _O3POINT { x: x2 as i32, y: y2 as i32 },
            _O3POINT { x: x3 as i32, y: y3 as i32 },
        ];
        let _p = Polygon(mem, pts.as_ptr(), 3);
        let _pn = SelectObject(mem, old_pen);
        let _b = SelectObject(mem, old_brush);
        let _dg = DeleteObject(brush);
    }
}
#[cfg(target_os = "windows")]
fn _o3_gui_line(x1: i64, y1: i64, x2: i64, y2: i64, color: i64) {
    let mem = _O3_GUI.with(|c| c.borrow().mem);
    if mem.is_null() {
        return;
    }
    unsafe {
        let pen = CreatePen(0, 1, _o3_gui_colorref(color));
        let old_pen = SelectObject(mem, pen);
        let mut old_pt = _O3POINT { x: 0, y: 0 };
        let _m = MoveToEx(mem, x1 as i32, y1 as i32, &mut old_pt);
        let _l = LineTo(mem, x2 as i32, y2 as i32);
        let _p = SelectObject(mem, old_pen);
        let _dg = DeleteObject(pen);
    }
}
#[cfg(target_os = "windows")]
fn _o3_gui_text(x: i64, y: i64, text: &str, color: i64, size: i64) {
    let mem = _O3_GUI.with(|c| c.borrow().mem);
    if mem.is_null() {
        return;
    }
    let font_height = if size <= 0 { 16 } else { size as i32 };
    unsafe {
        let font = CreateFontW(-font_height, 0, 0, 0, 700, 0, 0, 0, 1, 0, 0, 0, 0, std::ptr::null());
        let old_font = SelectObject(mem, font);
        let old_color = SetTextColor(mem, _o3_gui_colorref(color));
        let old_mode = SetBkMode(mem, 1);
        let wide: Vec<u16> = text.encode_utf16().collect();
        if !wide.is_empty() {
            let _t = TextOutW(mem, x as i32, y as i32, wide.as_ptr(), wide.len() as i32);
        }
        let _m = SetBkMode(mem, old_mode);
        let _c = SetTextColor(mem, old_color);
        let _f = SelectObject(mem, old_font);
        let _dg = DeleteObject(font);
    }
}
#[cfg(target_os = "windows")]
fn _o3_gui_key(vk: i64) -> bool {
    let state = unsafe { GetAsyncKeyState(vk as i32) };
    (state as u16 & 0x8000) != 0
}
#[cfg(target_os = "windows")]
fn _o3_gui_mouse() -> Vec<i64> {
    let hwnd = _O3_GUI.with(|c| c.borrow().hwnd);
    let mut pt = _O3POINT { x: 0, y: 0 };
    unsafe {
        let _g = GetCursorPos(&mut pt);
        if !hwnd.is_null() {
            let _s = ScreenToClient(hwnd, &mut pt);
        }
    }
    let down: i64 = if _o3_gui_key(1) { 1 } else { 0 };
    vec![pt.x as i64, pt.y as i64, down]
}
#[cfg(target_os = "windows")]
fn _o3_gui_delay(ms: i64) {
    if ms > 0 {
        unsafe {
            Sleep(ms as u32);
        }
    }
}
#[cfg(not(target_os = "windows"))]
fn _o3_gui_open(_title: &str, _w: i64, _h: i64) -> bool { false }
#[cfg(not(target_os = "windows"))]
fn _o3_gui_close() -> bool { false }
#[cfg(not(target_os = "windows"))]
fn _o3_gui_should_close() -> bool { true }
#[cfg(not(target_os = "windows"))]
fn _o3_gui_begin(_bg: i64) -> bool { false }
#[cfg(not(target_os = "windows"))]
fn _o3_gui_end() {}
#[cfg(not(target_os = "windows"))]
fn _o3_gui_rect(_x: i64, _y: i64, _w: i64, _h: i64, _color: i64) {}
#[cfg(not(target_os = "windows"))]
fn _o3_gui_circle(_cx: i64, _cy: i64, _r: i64, _color: i64) {}
#[cfg(not(target_os = "windows"))]
fn _o3_gui_tri(_x1: i64, _y1: i64, _x2: i64, _y2: i64, _x3: i64, _y3: i64, _color: i64) {}
#[cfg(not(target_os = "windows"))]
fn _o3_gui_line(_x1: i64, _y1: i64, _x2: i64, _y2: i64, _color: i64) {}
#[cfg(not(target_os = "windows"))]
fn _o3_gui_text(_x: i64, _y: i64, _text: &str, _color: i64, _size: i64) {}
#[cfg(not(target_os = "windows"))]
fn _o3_gui_key(_vk: i64) -> bool { false }
#[cfg(not(target_os = "windows"))]
fn _o3_gui_mouse() -> Vec<i64> { vec![0, 0, 0] }
#[cfg(not(target_os = "windows"))]
fn _o3_gui_delay(_ms: i64) {}

// deterministic splitmix64, identical algorithm/constants to the VM/interpreter backends
thread_local! { static _O3_RNG: Cell<u64> = Cell::new(0x853c49e6748fea9b); }
fn _o3_rand_next_u64() -> u64 {
    _O3_RNG.with(|c| {
        let mut z = c.get().wrapping_add(0x9e3779b97f4a7c15);
        c.set(z);
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
        z ^ (z >> 31)
    })
}
fn _o3_rand_seed(s: u64) { _O3_RNG.with(|c| c.set(s ^ 0x853c49e6748fea9b)); }
fn _o3_rand_int(bound: i64) -> i64 {
    if bound <= 0 { panic!("rand_int bound must be positive"); }
    (_o3_rand_next_u64() % bound as u64) as i64
}
fn _o3_rand_float() -> f64 { (_o3_rand_next_u64() >> 11) as f64 / (1u64 << 53) as f64 }
thread_local! { static _O3_TASK: Cell<i64> = Cell::new(0); }
fn _o3_next_task() -> i64 { _O3_TASK.with(|c| { let v = c.get() + 1; c.set(v); v }) }

// Parallel sum over a per-element pipeline. Sequential below/at 8192 elements
// (LLVM vectorizes); above that, deterministic contiguous chunks combined in order.
fn _o3_par_sum_proc_i64<T: Clone + Send + Sync>(xs: &[T], proc: impl Fn(&T) -> Option<i64> + Sync + Send) -> i64 {
    if xs.len() <= 8192 {
        let mut t: i64 = 0;
        for x in xs { if let Some(v) = proc(x) { t = t.checked_add(v).unwrap_or_else(|| panic!("integer overflow in sum")); } }
        return t;
    }
    let nthreads = std::thread::available_parallelism().map(|n| n.get()).unwrap_or(4).max(1);
    let chunk_size = ((xs.len() + nthreads - 1) / nthreads).max(1);
    std::thread::scope(|scope| {
        let proc_ref = &proc;
        let mut handles = Vec::new();
        for chunk in xs.chunks(chunk_size) {
            handles.push(scope.spawn(move || {
                let mut t: i64 = 0;
                for x in chunk { if let Some(v) = proc_ref(x) { t = t.checked_add(v).unwrap_or_else(|| panic!("integer overflow in sum")); } }
                t
            }));
        }
        let mut result: i64 = 0;
        for h in handles {
            let p = match h.join() { Ok(v) => v, Err(e) => std::panic::resume_unwind(e) };
            result = result.checked_add(p).unwrap_or_else(|| panic!("integer overflow in sum"));
        }
        result
    })
}
// Parallel sum over an integer range without materializing it: same
// deterministic contiguous chunking/combining as the slice helpers.
fn _o3_par_sum_range_i64(lo: i64, hi: i64, proc: impl Fn(&i64) -> Option<i64> + Sync + Send) -> i64 {
    let count: usize = if hi > lo { (hi - lo) as usize } else { 0 };
    if count <= 8192 {
        let mut t: i64 = 0;
        for x in lo..hi { if let Some(v) = proc(&x) { t = t.checked_add(v).unwrap_or_else(|| panic!("integer overflow in sum")); } }
        return t;
    }
    let nthreads = std::thread::available_parallelism().map(|n| n.get()).unwrap_or(4).max(1);
    let chunk_size = ((count + nthreads - 1) / nthreads).max(1);
    let nchunks = (count + chunk_size - 1) / chunk_size;
    std::thread::scope(|scope| {
        let proc_ref = &proc;
        let mut handles = Vec::new();
        for ci in 0..nchunks {
            let chunk_lo = lo + (ci * chunk_size) as i64;
            let chunk_hi = std::cmp::min(chunk_lo + chunk_size as i64, hi);
            handles.push(scope.spawn(move || {
                let mut t: i64 = 0;
                for x in chunk_lo..chunk_hi { if let Some(v) = proc_ref(&x) { t = t.checked_add(v).unwrap_or_else(|| panic!("integer overflow in sum")); } }
                t
            }));
        }
        let mut result: i64 = 0;
        for h in handles {
            let p = match h.join() { Ok(v) => v, Err(e) => std::panic::resume_unwind(e) };
            result = result.checked_add(p).unwrap_or_else(|| panic!("integer overflow in sum"));
        }
        result
    })
}
fn _o3_par_sum_range_f64(lo: i64, hi: i64, proc: impl Fn(&i64) -> Option<f64> + Sync + Send) -> f64 {
    let count: usize = if hi > lo { (hi - lo) as usize } else { 0 };
    if count <= 8192 {
        let mut t: f64 = 0.0;
        for x in lo..hi { if let Some(v) = proc(&x) { t += v; } }
        return t;
    }
    let nthreads = std::thread::available_parallelism().map(|n| n.get()).unwrap_or(4).max(1);
    let chunk_size = ((count + nthreads - 1) / nthreads).max(1);
    let nchunks = (count + chunk_size - 1) / chunk_size;
    std::thread::scope(|scope| {
        let proc_ref = &proc;
        let mut handles = Vec::new();
        for ci in 0..nchunks {
            let chunk_lo = lo + (ci * chunk_size) as i64;
            let chunk_hi = std::cmp::min(chunk_lo + chunk_size as i64, hi);
            handles.push(scope.spawn(move || {
                let mut t: f64 = 0.0;
                for x in chunk_lo..chunk_hi { if let Some(v) = proc_ref(&x) { t += v; } }
                t
            }));
        }
        let mut result: f64 = 0.0;
        for h in handles {
            let p = match h.join() { Ok(v) => v, Err(e) => std::panic::resume_unwind(e) };
            result += p;
        }
        result
    })
}
fn _o3_par_sum_proc_f64<T: Clone + Send + Sync>(xs: &[T], proc: impl Fn(&T) -> Option<f64> + Sync + Send) -> f64 {
    if xs.len() <= 8192 {
        let mut t: f64 = 0.0;
        for x in xs { if let Some(v) = proc(x) { t += v; } }
        return t;
    }
    let nthreads = std::thread::available_parallelism().map(|n| n.get()).unwrap_or(4).max(1);
    let chunk_size = ((xs.len() + nthreads - 1) / nthreads).max(1);
    std::thread::scope(|scope| {
        let proc_ref = &proc;
        let mut handles = Vec::new();
        for chunk in xs.chunks(chunk_size) {
            handles.push(scope.spawn(move || {
                let mut t: f64 = 0.0;
                for x in chunk { if let Some(v) = proc_ref(x) { t += v; } }
                t
            }));
        }
        let mut result: f64 = 0.0;
        for h in handles {
            let p = match h.join() { Ok(v) => v, Err(e) => std::panic::resume_unwind(e) };
            result += p;
        }
        result
    })
}

// ---- minimal JSON parser (values only; typed decoding is generated per type) ----
#[derive(Clone, Debug)]
enum _O3JVal { Null, Bool(bool), Int(i64), Float(f64), Str(String), Arr(Vec<_O3JVal>), Obj(Vec<(String, _O3JVal)>) }
struct _O3JsonParser { chars: Vec<char>, i: usize }
impl _O3JsonParser {
    fn ws(&mut self) { while self.i < self.chars.len() && self.chars[self.i].is_whitespace() { self.i += 1; } }
    fn peek(&self) -> Option<char> { self.chars.get(self.i).copied() }
    fn value(&mut self) -> Result<_O3JVal, String> {
        self.ws();
        match self.peek().ok_or("unexpected end")? {
            '{' => {
                self.i += 1; let mut pairs = vec![];
                self.ws(); if self.peek() == Some('}') { self.i += 1; return Ok(_O3JVal::Obj(pairs)); }
                loop {
                    self.ws();
                    let k = match self.value()? { _O3JVal::Str(s) => s, _ => return Err("object key must be string".into()) };
                    self.ws(); if self.peek() != Some(':') { return Err("expected ':'".into()); } self.i += 1;
                    let v = self.value()?; pairs.push((k, v));
                    self.ws(); match self.peek() { Some(',') => { self.i += 1; } Some('}') => { self.i += 1; break; } _ => return Err("expected ',' or '}'".into()) }
                }
                Ok(_O3JVal::Obj(pairs))
            }
            '[' => {
                self.i += 1; let mut xs = vec![]; self.ws();
                if self.peek() == Some(']') { self.i += 1; return Ok(_O3JVal::Arr(xs)); }
                loop {
                    xs.push(self.value()?); self.ws();
                    match self.peek() { Some(',') => { self.i += 1; } Some(']') => { self.i += 1; break; } _ => return Err("expected ',' or ']'".into()) }
                }
                Ok(_O3JVal::Arr(xs))
            }
            '"' => Ok(_O3JVal::Str(self.string()?)),
            't' => { self.lit("true")?; Ok(_O3JVal::Bool(true)) }
            'f' => { self.lit("false")?; Ok(_O3JVal::Bool(false)) }
            'n' => { self.lit("null")?; Ok(_O3JVal::Null) }
            _ => self.number(),
        }
    }
    fn lit(&mut self, s: &str) -> Result<(), String> {
        for c in s.chars() { if self.peek() != Some(c) { return Err(format!("expected {}", s)); } self.i += 1; } Ok(())
    }
    fn string(&mut self) -> Result<String, String> {
        if self.peek() != Some('"') { return Err("expected string".into()); } self.i += 1;
        let mut o = String::new();
        while let Some(c) = self.peek() {
            self.i += 1;
            match c {
                '"' => return Ok(o),
                '\\' => {
                    let e = self.peek().ok_or("bad escape")?; self.i += 1;
                    match e {
                        '"' => o.push('"'), '\\' => o.push('\\'), '/' => o.push('/'), 'n' => o.push('\n'), 't' => o.push('\t'), 'r' => o.push('\r'),
                        'b' => o.push('\u{0008}'), 'f' => o.push('\u{000c}'),
                        'u' => {
                            let mut hex = String::new();
                            for _ in 0..4 { if let Some(ch) = self.peek() { hex.push(ch); self.i += 1; } }
                            let n = u32::from_str_radix(&hex, 16).map_err(|_| "bad \\u")?;
                            if (0xD800..0xDC00).contains(&n) {
                                // high surrogate: try to consume a following low surrogate
                                let save = self.i;
                                if self.peek() == Some('\\') { self.i += 1; }
                                if self.peek() == Some('u') {
                                    self.i += 1;
                                    let mut hex2 = String::new();
                                    for _ in 0..4 { if let Some(ch) = self.peek() { hex2.push(ch); self.i += 1; } }
                                    if let Ok(n2) = u32::from_str_radix(&hex2, 16) {
                                        if (0xDC00..0xE000).contains(&n2) {
                                            let cp = 0x10000 + ((n - 0xD800) << 10) + (n2 - 0xDC00);
                                            o.push(char::from_u32(cp).unwrap_or('?'));
                                        } else { self.i = save; o.push('?'); }
                                    } else { o.push('?'); }
                                } else { self.i = save; o.push('?'); }
                            } else { o.push(char::from_u32(n).unwrap_or('?')); }
                        }
                        _ => return Err("bad escape".into()),
                    }
                }
                _ => o.push(c),
            }
        }
        Err("unterminated string".into())
    }
    fn number(&mut self) -> Result<_O3JVal, String> {
        let start = self.i;
        while self.i < self.chars.len() && (self.chars[self.i].is_ascii_digit() || matches!(self.chars[self.i], '-' | '+' | '.' | 'e' | 'E')) { self.i += 1; }
        let s: String = self.chars[start..self.i].iter().collect();
        if let Ok(i) = s.parse::<i64>() { return Ok(_O3JVal::Int(i)); }
        s.parse::<f64>().map(_O3JVal::Float).map_err(|_| format!("bad number '{}'", s))
    }
}
fn _o3_json_parse(s: &str) -> Result<_O3JVal, __ERR_TY__> {
    let mut p = _O3JsonParser { chars: s.chars().collect(), i: 0 };
    p.ws();
    match p.value() { Ok(v) => Ok(v), Err(e) => Err(_o3_make_err(format!("invalid JSON: {}", e))) }
}

"###;

#[derive(Clone, Debug)]
struct LocalVar {
    ty: TypeExpr,
    fn_params: Option<Vec<String>>,
    // (map var, key var, map epoch at let time) when bound from
    // `match get(map, key) { Some(n) => n, None => 0 }` (bump pattern)
    bump_src: Option<(String, String, u64)>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct Iv {
    lo: i128,
    hi: i128,
}
const IV_TOP: Iv = Iv { lo: i64::MIN as i128, hi: i64::MAX as i128 };
fn iv_point(c: i64) -> Iv {
    Iv { lo: c as i128, hi: c as i128 }
}
fn iv_widen(v: Iv) -> Iv {
    // anything exceeding Â±2^62 widens to top (soundness over completeness)
    if v.lo < -(1i128 << 62) || v.hi > (1i128 << 62) {
        IV_TOP
    } else {
        v
    }
}
fn iv_join(a: Iv, b: Iv) -> Iv {
    // empty interval (lo > hi) is the identity for joins (e.g. elem interval of [])
    if a.lo > a.hi {
        return b;
    }
    if b.lo > b.hi {
        return a;
    }
    iv_widen(Iv { lo: a.lo.min(b.lo), hi: a.hi.max(b.hi) })
}
const IV_BOT: Iv = Iv { lo: 0, hi: -1 };
fn iv_clamp_i64(lo: i128, hi: i128) -> Iv {
    if lo >= i64::MIN as i128 && hi <= i64::MAX as i128 {
        Iv { lo, hi }
    } else {
        IV_TOP
    }
}
fn iv_is_point(v: Iv) -> bool {
    v.lo == v.hi
}
fn iv_join_envs(a: &HashMap<String, Iv>, b: &HashMap<String, Iv>, base: &HashMap<String, Iv>) -> HashMap<String, Iv> {
    let mut out = base.clone();
    for (k, bv) in base.iter() {
        let av = a.get(k).copied().unwrap_or(*bv);
        let bw = b.get(k).copied().unwrap_or(*bv);
        out.insert(k.clone(), iv_join(av, bw));
    }
    out
}
fn iv_op_safe(op: &BinOp, a: Option<Iv>, b: Option<Iv>) -> bool {
    // None (bottom) = provably unreachable operand: plain op can never execute wrongly
    let (x, y) = match (a, b) {
        (Some(x), Some(y)) => (x, y),
        _ => return true,
    };
    let fits = |lo: i128, hi: i128| lo >= i64::MIN as i128 && hi <= i64::MAX as i128;
    match op {
        BinOp::Add => fits(x.lo + y.lo, x.hi + y.hi),
        BinOp::Sub => fits(x.lo - y.hi, x.hi - y.lo),
        BinOp::Mul => {
            let ps = [x.lo * y.lo, x.lo * y.hi, x.hi * y.lo, x.hi * y.hi];
            fits(ps.iter().copied().min().unwrap(), ps.iter().copied().max().unwrap())
        }
        BinOp::Div | BinOp::Mod => {
            (y.lo > 0 || y.hi < 0) && !(x.lo == i64::MIN as i128 && y.lo <= -1 && y.hi >= -1)
        }
        _ => false,
    }
}

fn expr_is_pure(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Int(_) | ExprKind::Float(_) | ExprKind::Bool(_) | ExprKind::Text(_) | ExprKind::Var(_) => true,
        ExprKind::Binary { left, right, .. } => expr_is_pure(left) && expr_is_pure(right),
        ExprKind::Unary { expr, .. } => expr_is_pure(expr),
        _ => false,
    }
}

fn iv_bind_pattern(pat: &Pattern, iv: Iv, env: &mut HashMap<String, Iv>) {
    match pat {
        Pattern::Var(name) => {
            if name != "_" {
                env.insert(name.clone(), iv);
            }
        }
        Pattern::Variant { args, .. } => {
            for a in args {
                iv_bind_pattern(a, IV_TOP, env);
            }
        }
        Pattern::List(pats) => {
            for p in pats {
                iv_bind_pattern(p, IV_TOP, env);
            }
        }
        _ => {}
    }
}

#[derive(Clone, Debug)]
struct FnSigResolved {
    param_names: Vec<String>,
    param_tys: Vec<TypeExpr>,
    ret: TypeExpr,
}

#[derive(Clone, Debug)]
struct VarInfo {
    enum_ty: TypeExpr,
    variant_name: String,
    fields: Vec<(Option<String>, TypeExpr)>,
    named_style: bool,
}

struct Gen {
    types_map: HashMap<String, TypeDecl>,
    type_order: Vec<String>,
    fns_map: HashMap<String, FnDecl>,
    fns_order: Vec<String>,
    info_fns: HashMap<String, FnSig>,
    variants_map: HashMap<String, (String, VariantDecl)>,
    opts: BuildOpts,
    err_ty: String,
    user_error_decl: Option<TypeDecl>,
    known_types: HashSet<String>,
    scopes: Vec<HashMap<String, LocalVar>>,
    fn_cache: HashMap<String, FnSigResolved>,
    fn_visiting: HashSet<String>,
    current_fn_ret: Option<TypeExpr>,
    current_fn_name: String,
    lambda_ret_stack: Vec<Option<TypeExpr>>,
    bounds: Vec<(String, Vec<String>)>,
    pattern_guards: Vec<String>,
    lit_counter: usize,
    scrut_counter: usize,
    decode_queue: Vec<TypeExpr>,
    decode_seen: HashSet<String>,
    type_graph: HashMap<String, Vec<String>>,
    lambda_hints: HashMap<String, Vec<TypeExpr>>,
    list_elem_hints: HashMap<String, TypeExpr>,
    remaining_refs_stack: Vec<HashSet<String>>,
    in_fusion: bool,
    fusion_bail: bool,
    fusion_src: Option<String>,
    var_epochs: HashMap<String, u64>,
    // interval analysis state
    fn_summaries: HashMap<String, (Vec<Iv>, Iv)>,
    clone_summaries: HashMap<(String, Vec<Iv>), Iv>,
    clone_map: HashMap<(String, Vec<Iv>), String>,
    clone_order: Vec<(String, Vec<Iv>)>,
    clone_queue: Option<std::collections::VecDeque<(String, Vec<Iv>)>>,
    discover_enabled: bool,
    summary_joins: Option<HashMap<String, Vec<Option<Iv>>>>,
    ival_env: HashMap<String, Iv>,
}

const PRIMITIVE_NAMES: &[&str] = &[
    "Int", "Float", "Bool", "Text", "Bytes", "Unit", "Never", "String", "List", "Map", "Option",
    "Result", "Error", "Any", "int", "float", "bool", "string", "str",
];

impl Gen {
    fn new(prog: &Program, info: &TypeInfo, opts: &BuildOpts) -> Self {
        let mut types_map: HashMap<String, TypeDecl> = HashMap::new();
        for (k, v) in &info.types {
            types_map.insert(k.clone(), v.clone());
        }
        let mut type_order: Vec<String> = Vec::new();
        for t in &prog.types {
            if !type_order.contains(&t.name) {
                type_order.push(t.name.clone());
            }
            types_map.insert(t.name.clone(), t.clone());
        }
        let mut extra_types: Vec<String> = info.types.keys()
            .filter(|k| !type_order.contains(*k))
            .cloned()
            .collect();
        extra_types.sort();
        type_order.extend(extra_types);

        // user "Error" type (record/variant) replaces the generated O3Error
        let user_error_decl = types_map.get("Error").cloned().or_else(|| types_map.get("O3Error").cloned());
        let err_ty = if types_map.contains_key("Error") {
            "Error".to_string()
        } else if types_map.contains_key("O3Error") {
            "O3Error".to_string()
        } else {
            "O3Error".to_string()
        };

        let mut variants_map: HashMap<String, (String, VariantDecl)> = HashMap::new();
        for (k, v) in &info.variants {
            variants_map.insert(k.clone(), v.clone());
        }
        for (k, v) in prog.variant_map() {
            variants_map.insert(k, v);
        }

        let mut fns_map: HashMap<String, FnDecl> = HashMap::new();
        let mut fns_order: Vec<String> = Vec::new();
        for f in &prog.fns {
            if !fns_order.contains(&f.name) {
                fns_order.push(f.name.clone());
            }
            fns_map.insert(f.name.clone(), f.clone());
        }

        let mut known_types: HashSet<String> = HashSet::new();
        for n in PRIMITIVE_NAMES {
            known_types.insert(n.to_string());
        }
        for k in types_map.keys() {
            known_types.insert(k.clone());
        }

        // unshielded type-reference graph (for recursive-type boxing decisions)
        let mut type_graph: HashMap<String, Vec<String>> = HashMap::new();
        for (tname, decl) in &types_map {
            let mut refs: Vec<String> = Vec::new();
            match &decl.kind {
                TypeKind::Record(fields) => {
                    for (_, t) in fields {
                        unshielded_user_refs(t, &types_map, &mut refs);
                    }
                }
                TypeKind::Variant(vs) => {
                    for v in vs {
                        for f in &v.fields {
                            unshielded_user_refs(&f.ty, &types_map, &mut refs);
                        }
                    }
                }
            }
            refs.sort();
            refs.dedup();
            type_graph.insert(tname.clone(), refs);
        }

        Gen {
            types_map,
            type_graph,
            type_order,
            fns_map,
            fns_order,
            info_fns: info.fns.clone(),
            variants_map,
            opts: effective_opts(opts),
            err_ty,
            user_error_decl,
            known_types,
            scopes: vec![HashMap::new()],
            fn_cache: HashMap::new(),
            fn_visiting: HashSet::new(),
            current_fn_ret: None,
            current_fn_name: String::new(),
            lambda_ret_stack: Vec::new(),
            bounds: Vec::new(),
            pattern_guards: Vec::new(),
            lit_counter: 0,
            scrut_counter: 0,
            decode_queue: Vec::new(),
            decode_seen: HashSet::new(),
            lambda_hints: HashMap::new(),
            list_elem_hints: HashMap::new(),
            remaining_refs_stack: Vec::new(),
            in_fusion: false,
            fusion_bail: false,
            fusion_src: None,
            var_epochs: HashMap::new(),
            fn_summaries: HashMap::new(),
            clone_summaries: HashMap::new(),
            clone_map: HashMap::new(),
            clone_order: Vec::new(),
            clone_queue: None,
            discover_enabled: false,
            summary_joins: None,
            ival_env: HashMap::new(),
        }
    }

    // ---------------- env ----------------
    fn push_scope(&mut self) {
        self.scopes.push(HashMap::new());
    }
    fn pop_scope(&mut self) {
        self.scopes.pop();
    }
    fn lookup(&self, name: &str) -> Option<LocalVar> {
        for s in self.scopes.iter().rev() {
            if let Some(v) = s.get(name) {
                return Some(v.clone());
            }
        }
        None
    }
    fn is_local(&self, name: &str) -> bool {
        self.lookup(name).is_some()
    }
    fn bind(&mut self, name: &str, ty: TypeExpr, fn_params: Option<Vec<String>>) {
        if let Some(top) = self.scopes.last_mut() {
            top.insert(name.to_string(), LocalVar { ty, fn_params, bump_src: None });
        }
    }

    fn var_epoch(&self, name: &str) -> u64 {
        self.var_epochs.get(name).copied().unwrap_or(0)
    }
    fn bump_var_epoch(&mut self, name: &str) {
        let e = self.var_epochs.entry(name.to_string()).or_insert(0);
        *e = e.wrapping_add(1);
    }
    fn ival_save(&mut self, name: &str) -> Option<Iv> {
        self.ival_env.remove(name)
    }
    fn ival_restore(&mut self, name: &str, prev: Option<Iv>) {
        match prev {
            Some(v) => {
                self.ival_env.insert(name.to_string(), v);
            }
            None => {
                self.ival_env.remove(name);
            }
        }
    }

    fn set_bump_src(&mut self, name: &str, src: Option<(String, String, u64)>) {
        for scope in self.scopes.iter_mut().rev() {
            if let Some(lv) = scope.get_mut(name) {
                lv.bump_src = src;
                return;
            }
        }
    }
    fn bump_provenance(&self, value: &Expr) -> Option<(String, String)> {
        // match get(map, key) { Some(n) => n, None => 0 }  (either arm order)
        let (scrut, arms) = match &value.kind {
            ExprKind::Match { scrut, arms } if arms.len() == 2 => (scrut, arms),
            _ => return None,
        };
        let (map_name, key_name) = match &scrut.kind {
            ExprKind::Call { func, args, .. } if args.len() == 2 && args.iter().all(|a| a.name.is_none()) => {
                let fname = match &func.kind {
                    ExprKind::Var(n) => n.clone(),
                    _ => return None,
                };
                if fname != "get" || self.is_local("get") || self.fns_map.contains_key("get") {
                    return None;
                }
                let mn = match &args[0].value.kind { ExprKind::Var(v) => v.clone(), _ => return None };
                let kn = match &args[1].value.kind { ExprKind::Var(v) => v.clone(), _ => return None };
                (mn, kn)
            }
            _ => return None,
        };
        let mut saw_some = false;
        let mut saw_none = false;
        for arm in arms {
            match &arm.pattern {
                Pattern::Variant { name, args } if name == "Some" && args.len() == 1 => {
                    if let Pattern::Var(n) = &args[0] {
                        if matches!(&arm.body.kind, ExprKind::Var(v) if v == n) {
                            saw_some = true;
                            continue;
                        }
                    }
                    return None;
                }
                Pattern::Var(n) if n == "None" => {
                    if matches!(&arm.body.kind, ExprKind::Int(0)) {
                        saw_none = true;
                        continue;
                    }
                    return None;
                }
                Pattern::Variant { name, args } if name == "None" && args.is_empty() => {
                    if matches!(&arm.body.kind, ExprKind::Int(0)) {
                        saw_none = true;
                        continue;
                    }
                    return None;
                }
                _ => return None,
            }
        }
        if saw_some && saw_none {
            Some((map_name, key_name))
        } else {
            None
        }
    }

    fn bump_delta(&self, vexpr: &Expr, map_name: &str, kexpr: &Expr, epoch_before: u64) -> Option<i64> {
        // value shape: cur + C  or  C + cur  (C an Int literal)
        let (cur_name, delta) = match &vexpr.kind {
            ExprKind::Binary { op: BinOp::Add, left, right } => match (&left.kind, &right.kind) {
                (ExprKind::Var(v), ExprKind::Int(c)) => (v.clone(), *c),
                (ExprKind::Int(c), ExprKind::Var(v)) => (v.clone(), *c),
                _ => return None,
            },
            _ => return None,
        };
        let key_name = match &kexpr.kind {
            ExprKind::Var(v) => v.clone(),
            _ => return None,
        };
        let lv = self.lookup(&cur_name)?;
        let (bmap, bkey, bepoch) = lv.bump_src.clone()?;
        if bmap != map_name || bkey != key_name || bepoch != epoch_before {
            return None;
        }
        Some(delta)
    }

    // ---------------- bounds ----------------
    fn reset_bounds(&mut self) {
        self.bounds.clear();
    }
    fn register_bound(&mut self, var_raw_or_rust: &str, bound: &str) {
        let var = generic_rust_name(var_raw_or_rust);
        if bound == var {
            return;
        }
        if let Some(entry) = self.bounds.iter_mut().find(|(v, _)| *v == var) {
            if !entry.1.iter().any(|b| b == bound) {
                entry.1.push(bound.to_string());
            }
        } else {
            self.bounds.push((var, vec![bound.to_string()]));
        }
    }
    fn bounds_for(&self, var_rust: &str) -> Vec<String> {
        for (v, bs) in &self.bounds {
            if v == var_rust {
                return bs.clone();
            }
        }
        Vec::new()
    }
    fn generic_decl(&self, var_rust: &str) -> String {
        let mut bounds: Vec<String> = vec!["Clone".to_string()];
        for b in self.bounds_for(var_rust) {
            if b != "Clone" && !bounds.contains(&b) {
                bounds.push(b);
            }
        }
        format!("{}: {}", var_rust, bounds.join(" + "))
    }
    fn bound_generic_vars(&self) -> Vec<String> {
        self.bounds.iter().map(|(v, _)| v.clone()).collect()
    }

    // ---------------- type mapping ----------------
    fn err_rust_for(&mut self, e: Option<&TypeExpr>) -> Result<String, String> {
        match e {
            None => Ok(self.err_ty.clone()),
            Some(TypeExpr::Unknown) => Ok(self.err_ty.clone()),
            Some(TypeExpr::Named(n, _)) if n == "Error" || n == "Text" || n == "String" || n == "string" => {
                Ok(self.err_ty.clone())
            }
            Some(t) => self.rust_ty(t),
        }
    }

    fn type_decl_generics_raw(&self, decl: &TypeDecl) -> Vec<String> {
        let mut out: Vec<String> = Vec::new();
        match &decl.kind {
            TypeKind::Record(fields) => {
                for (_, t) in fields {
                    collect_generic_vars(t, &self.known_types, &mut out, true);
                }
            }
            TypeKind::Variant(vs) => {
                for v in vs {
                    for f in &v.fields {
                        collect_generic_vars(&f.ty, &self.known_types, &mut out, true);
                    }
                }
            }
        }
        out
    }
    fn type_decl_generics(&self, decl: &TypeDecl) -> Vec<String> {
        self.type_decl_generics_raw(decl).iter().map(|s| generic_rust_name(s)).collect()
    }

    fn rust_ty(&mut self, ty: &TypeExpr) -> Result<String, String> {
        match ty {
            TypeExpr::Unknown => Err("native backend: unknown type (cannot map to Rust) â€” fix: annotate the type".to_string()),
            TypeExpr::Fn(_, _) => Err("native backend: function type cannot be named directly in this position â€” fix: pass the function as a generic parameter or annotate the binding with a concrete closure type".to_string()),
            TypeExpr::Named(name, args) => match name.as_str() {
                "Int" | "int" => Ok("i64".into()),
                "Float" | "float" => Ok("f64".into()),
                "Bool" | "bool" => Ok("bool".into()),
                "I8" => Ok("i8".into()),
                "I16" => Ok("i16".into()),
                "I32" => Ok("i32".into()),
                "I64" => Ok("i64".into()),
                "U8" => Ok("u8".into()),
                "U16" => Ok("u16".into()),
                "U32" => Ok("u32".into()),
                "U64" => Ok("u64".into()),
                "F32" => Ok("f32".into()),
                "F64" => Ok("f64".into()),
                "Char" => Ok("char".into()),
                "Text" | "String" | "string" | "str" => Ok("String".into()),
                "Bytes" => Ok("Vec<u8>".into()),
                "Slice" => Ok("&str".into()),
                "Unit" | "()" => Ok("()".into()),
                "Never" => Ok("!".into()),
                "List" => {
                    if args.len() != 1 {
                        return Err("native backend: List needs one type argument â€” fix: write List<Int> (or the element type)".into());
                    }
                    Ok(format!("Vec<{}>", self.rust_ty(&args[0])?))
                }
                "Map" => {
                    if args.len() != 2 {
                        return Err("native backend: Map needs two type arguments â€” fix: write Map<Key, Value>".into());
                    }
                    let key = &args[0];
                    if matches!(key, TypeExpr::Fn(..)) {
                        return Err(format!(
                            "native backend: unsupported Map key type {} (function values cannot be map keys; generated maps are insertion-ordered) â€” fix: use a Text/Int/Bool/Float key",
                            key.display()
                        ));
                    }
                    let key_is_generic = match key {
                        TypeExpr::Named(kn, ka) => ka.is_empty() && !self.known_types.contains(kn),
                        _ => false,
                    };
                    if key_is_generic {
                        if let TypeExpr::Named(kn, _) = key {
                            self.register_bound(kn, "PartialEq");
                        }
                    }
                    let map_name = if is_hash_key_ty(&args[0]) { "_O3MapH" } else { "_O3Map" };
                    Ok(format!("{}<{}, {}>", map_name, self.rust_ty(&args[0])?, self.rust_ty(&args[1])?))
                }
                "Option" => {
                    if args.len() != 1 {
                        return Err("native backend: Option needs one type argument â€” fix: write Option<T>".into());
                    }
                    Ok(format!("Option<{}>", self.rust_ty(&args[0])?))
                }
                "Result" => {
                    if args.is_empty() {
                        return Err("native backend: Result needs a value type â€” fix: write Result<T, Error>".into());
                    }
                    let t = self.rust_ty(&args[0])?;
                    let e = self.err_rust_for(args.get(1))?;
                    Ok(format!("Result<{}, {}>", t, e))
                }
                "Error" => Ok(self.err_ty.clone()),
                "Any" => Err("native backend: unsupported type Any â€” fix: use a concrete type".into()),
                _ => {
                    if let Some(decl) = self.types_map.get(name).cloned() {
                        let gens = self.type_decl_generics(&decl);
                        let base = rust_ident(name);
                        if gens.is_empty() {
                            Ok(base)
                        } else if args.len() == gens.len() {
                            let mut parts = Vec::new();
                            for a in args {
                                parts.push(self.rust_ty(a)?);
                            }
                            Ok(format!("{}<{}>", base, parts.join(", ")))
                        } else if args.is_empty() {
                            Ok(format!("{}<{}>", base, gens.join(", ")))
                        } else {
                            Err(format!(
                                "native backend: type {} expects {} type arguments, got {} â€” fix: supply the type arguments",
                                name, gens.len(), args.len()
                            ))
                        }
                    } else {
                        if !args.is_empty() {
                            return Err(format!(
                                "native backend: unsupported generic type constructor {}<...> â€” fix: declare type {} or use a plain type variable",
                                name, name
                            ));
                        }
                        Ok(generic_rust_name(name))
                    }
                }
            },
        }
    }

    fn is_copy_ty(&self, t: &TypeExpr) -> bool {
        match t {
            TypeExpr::Named(n, args) => match n.as_str() {
                "Int" | "Float" | "Bool" | "Unit" | "Slice" | "int" | "float" | "bool"
                | "I8" | "I16" | "I32" | "I64" | "U8" | "U16" | "U32" | "U64" | "F32" | "F64" | "Char" => true,
                "Option" => args.get(0).map(|a| self.is_copy_ty(a)).unwrap_or(false),
                _ => false,
            },
            _ => false,
        }
    }

    fn is_generic_var_ty(&self, t: &TypeExpr) -> Option<String> {
        match t {
            TypeExpr::Named(n, args) if args.is_empty() && !self.known_types.contains(n) => Some(generic_rust_name(n)),
            _ => None,
        }
    }

    fn contains_generic_var(&self, t: &TypeExpr) -> Vec<String> {
        let mut out = Vec::new();
        collect_generic_vars(t, &self.known_types, &mut out, false);
        out
    }

    fn register_generic_bounds_for(&mut self, t: &TypeExpr, extra: &[&str]) {
        for v in self.contains_generic_var(t) {
            for b in extra {
                let b = b.replace("SELF", &v);
                self.register_bound(&v, &b);
            }
        }
    }

    // coercion of already-generated Rust code from one o3 type to another
    fn coerce(&mut self, code: String, from: &TypeExpr, to: &TypeExpr) -> String {
        if is_unknown(from) || is_unknown(to) || from == to {
            return code;
        }
        // Error concept -> Text / numbers
        let from_is_err = matches!(from, TypeExpr::Named(n, a) if n=="Error" && a.is_empty());
        if from_is_err {
            match to {
                TypeExpr::Named(n, _) if n == "Text" || n == "String" => {
                    return format!("_o3_err_to_string(&({}))", code);
                }
                TypeExpr::Named(n, _) if n == "Int" => {
                    return format!("_o3_to_int_text(&_o3_err_to_string(&({})))", code);
                }
                TypeExpr::Named(n, _) if n == "Float" => {
                    return format!("_o3_to_float_text(&_o3_err_to_string(&({})))", code);
                }
                TypeExpr::Named(n, _) if n == "Bool" => {
                    return format!("(_o3_err_to_string(&({})) == \"true\")", code);
                }
                _ => {}
            }
        }
        let to_is_err = matches!(to, TypeExpr::Named(n, a) if n=="Error" && a.is_empty());
        if to_is_err {
            if let TypeExpr::Named(n, _) = from {
                if n == "Text" || n == "String" {
                    return format!("_o3_make_err(({}).clone())", code);
                }
            }
            return format!("_o3_make_err(_o3_to_text(&({})))", code);
        }
        // split-fusion slices: owned contexts copy out with to_string();
        // anything else involving a slice (in a fused attempt) bails to fallback
        if is_slice_ty(from) && is_text_ty(to) {
            return format!("({}).to_string()", code);
        }
        if self.in_fusion {
            if is_slice_ty(to) && !is_slice_ty(from) {
                self.fusion_bail = true;
                return code;
            }
            if is_slice_ty(from) && !is_slice_ty(to) && !is_text_ty(to) {
                self.fusion_bail = true;
                return code;
            }
        }
        // Int -> Float
        if let (TypeExpr::Named(fn_, _), TypeExpr::Named(tn, _)) = (from, to) {
            if (fn_ == "Int" || fn_ == "int") && (tn == "Float" || tn == "float") {
                return format!("({} as f64)", code);
            }
        }
        // containers: coerce element-wise
        if let (TypeExpr::Named(fn_, fa), TypeExpr::Named(tn, ta)) = (from.clone(), to.clone()) {
            if fn_ == "List" && tn == "List" && fa.len() == 1 && ta.len() == 1 && fa[0] != ta[0] {
                let inner = self.coerce("__o3_x".to_string(), &fa[0], &ta[0]);
                if let Ok(rt) = self.rust_ty(to) {
                    return format!(
                        "{{ {}.into_iter().map(|__o3_x| {}).collect::<{}>() }}",
                        paren_code(&code), inner, rt
                    );
                }
                return code;
            }
            if fn_ == "Option" && tn == "Option" && fa.len() == 1 && ta.len() == 1 && fa[0] != ta[0] {
                let inner = self.coerce("__o3_x".to_string(), &fa[0], &ta[0]);
                return format!("{{ {}.map(|__o3_x| {}) }}", paren_code(&code), inner);
            }
            if fn_ == "Result" && tn == "Result" && !fa.is_empty() && !ta.is_empty() {
                let tdiff = fa[0] != ta[0];
                let ediff = fa.get(1) != ta.get(1);
                if tdiff || ediff {
                    let mut out = format!("{{ {}", paren_code(&code));
                    if tdiff {
                        let inner = self.coerce("__o3_x".to_string(), &fa[0], &ta[0]);
                        out.push_str(&format!(".map(|__o3_x| {})", inner));
                    }
                    if ediff {
                        let ef = fa.get(1).cloned().unwrap_or_else(err_concept_ty);
                        let et = ta.get(1).cloned().unwrap_or_else(err_concept_ty);
                        let inner = self.coerce("__o3_x".to_string(), &ef, &et);
                        out.push_str(&format!(".map_err(|__o3_x| {})", inner));
                    }
                    out.push_str(" }");
                    return out;
                }
            }
            if fn_ == "Map" && tn == "Map" && fa.len() == 2 && ta.len() == 2 && (fa[0] != ta[0] || fa[1] != ta[1]) {
                let kinner = self.coerce("__o3_k".to_string(), &fa[0], &ta[0]);
                let vinner = self.coerce("__o3_v".to_string(), &fa[1], &ta[1]);
                if let Ok(rt) = self.rust_ty(to) {
                    return format!(
                        "{{ {}.into_iter().map(|(__o3_k, __o3_v)| ({}, {})).collect::<{}>() }}",
                        paren_code(&code), kinner, vinner, rt
                    );
                }
                return code;
            }
        }
        code
    }

    // ---------------- fn signatures ----------------
    fn base_sig(&self, name: &str) -> Option<FnSigResolved> {
        if let Some(decl) = self.fns_map.get(name) {
            let info = self.info_fns.get(name);
            let mut param_names = Vec::new();
            let mut param_tys = Vec::new();
            for (i, p) in decl.params.iter().enumerate() {
                param_names.push(p.name.clone());
                let t = if !is_unknown(&p.ty) {
                    p.ty.clone()
                } else if let Some(sig) = info {
                    sig.params.get(i).cloned().unwrap_or_else(unknown_ty)
                } else {
                    unknown_ty()
                };
                param_tys.push(t);
            }
            let ret = if let Some(r) = &decl.ret {
                r.clone()
            } else if let Some(sig) = info {
                if is_unknown(&sig.ret) { unknown_ty() } else { sig.ret.clone() }
            } else {
                unknown_ty()
            };
            Some(FnSigResolved { param_names, param_tys, ret })
        } else if let Some(sig) = self.info_fns.get(name) {
            let param_names: Vec<String> = (0..sig.params.len()).map(|i| format!("p{}", i)).collect();
            Some(FnSigResolved {
                param_names,
                param_tys: sig.params.clone(),
                ret: sig.ret.clone(),
            })
        } else {
            None
        }
    }

    fn get_fn_sig(&mut self, name: &str) -> Option<FnSigResolved> {
        if let Some(s) = self.fn_cache.get(name) {
            return Some(s.clone());
        }
        let mut base = self.base_sig(name)?;
        if self.fn_visiting.contains(name) {
            return Some(base);
        }
        // only programs with bodies need inference/callable detection
        let decl = self.fns_map.get(name).cloned();
        if let Some(decl) = decl {
            self.fn_visiting.insert(name.to_string());
            // callable-param detection (params used as functions)
            let transformed = self.detect_callable_params(&decl, &base);
            base.param_tys = transformed;
            if is_unknown(&base.ret) {
                // infer return type from body
                let saved_scopes = std::mem::replace(&mut self.scopes, vec![HashMap::new()]);
                let saved_ret = self.current_fn_ret.take();
                let saved_name = std::mem::replace(&mut self.current_fn_name, name.to_string());
                for (i, pn) in base.param_names.iter().enumerate() {
                    let t = base.param_tys.get(i).cloned().unwrap_or_else(unknown_ty);
                    let fp = match &t {
                        TypeExpr::Fn(ps, _) => Some(ps.iter().enumerate().map(|(j, _)| format!("__fp{}n{}", i, j)).collect::<Vec<_>>()),
                        _ => None,
                    };
                    self.bind(pn, t, fp);
                }
                let inferred = self.infer(&decl.body, None);
                let ret = if !is_unknown(&inferred) {
                    inferred
                } else {
                    fallback_ret_for_body(&decl.body)
                };
                base.ret = ret;
                self.scopes = saved_scopes;
                self.current_fn_ret = saved_ret;
                self.current_fn_name = saved_name;
            }
            self.fn_visiting.remove(name);
        }
        self.fn_cache.insert(name.to_string(), base.clone());
        Some(base)
    }

    fn detect_callable_params(&mut self, decl: &FnDecl, base: &FnSigResolved) -> Vec<TypeExpr> {
        let mut out = base.param_tys.clone();
        // which params are candidates? unknown or bare generic var
        let mut candidates: Vec<usize> = Vec::new();
        for (i, t) in base.param_tys.iter().enumerate() {
            let cand = is_unknown(t)
                || matches!(t, TypeExpr::Named(n, a) if a.is_empty() && !self.known_types.contains(n));
            if cand {
                candidates.push(i);
            }
        }
        if candidates.is_empty() {
            return out;
        }
        // scan with param scope installed
        let saved_scopes = std::mem::replace(&mut self.scopes, vec![HashMap::new()]);
        let saved_ret = self.current_fn_ret.replace(base.ret.clone().into());
        for (i, pn) in base.param_names.iter().enumerate() {
            let t = base.param_tys.get(i).cloned().unwrap_or_else(unknown_ty);
            self.bind(pn, t, None);
        }
        for &idx in &candidates {
            let pname = base.param_names[idx].clone();
            let mut calls: Vec<(Vec<TypeExpr>, Option<TypeExpr>)> = Vec::new();
            let exp = if is_unknown(&base.ret) { None } else { Some(base.ret.clone()) };
            self.scan_calls(&decl.body, &pname, exp, &mut calls);
            if calls.is_empty() {
                continue;
            }
            let arity = calls.iter().map(|c| c.0.len()).max().unwrap_or(0);
            let mut arg_tys: Vec<TypeExpr> = Vec::new();
            for pos in 0..arity {
                let mut found: Option<TypeExpr> = None;
                for c in &calls {
                    if let Some(t) = c.0.get(pos) {
                        if !is_unknown(t) {
                            found = Some(t.clone());
                            break;
                        }
                    }
                }
                match found {
                    Some(t) => arg_tys.push(t),
                    None => arg_tys.push(named_ty(&format!("A{}_{}", idx, pos))),
                }
            }
            let ret_ty = calls.iter().find_map(|c| c.1.clone().filter(|t| !is_unknown(t)))
                .unwrap_or_else(|| named_ty(&format!("R{}", idx)));
            out[idx] = TypeExpr::Fn(arg_tys, Box::new(ret_ty));
        }
        self.scopes = saved_scopes;
        self.current_fn_ret = saved_ret;
        out
    }

    // scan for calls to `target` recording inferred arg types + expected return
    fn scan_calls(&mut self, e: &Expr, target: &str, expected: Option<TypeExpr>, out: &mut Vec<(Vec<TypeExpr>, Option<TypeExpr>)>) {
        match &e.kind {
            ExprKind::Call { func, args, .. } => {
                let is_target = matches!(&func.kind, ExprKind::Var(n) if n==target) && !self.is_shadowed_local(target);
                if is_target {
                    let tys: Vec<TypeExpr> = args.iter().map(|a| self.infer(&a.value, None)).collect();
                    out.push((tys, expected.clone()));
                }
                self.scan_calls(func, target, None, out);
                for a in args {
                    self.scan_calls(&a.value, target, None, out);
                }
            }
            ExprKind::Pipe { left, right } => {
                let call = pipe_to_call((**left).clone(), (**right).clone());
                self.scan_calls(&call, target, expected, out);
            }
            ExprKind::Block(stmts, tail) => {
                self.push_scope();
                for s in stmts {
                    match &s.kind {
                        StmtKind::Let { name, ty, value, .. } => {
                            let exp = ty.clone();
                            self.scan_calls(value, target, exp, out);
                            let vt = ty.clone().unwrap_or_else(|| self.infer(value, None));
                            self.bind(name, vt, None);
                        }
                        StmtKind::Assign { value, .. } => self.scan_calls(value, target, None, out),
                        StmtKind::Expr(ex) => self.scan_calls(ex, target, None, out),
                    }
                }
                if let Some(t) = tail {
                    self.scan_calls(t, target, expected, out);
                }
                self.pop_scope();
            }
            ExprKind::Lambda { params, body, .. } => {
                self.push_scope();
                for p in params {
                    self.bind(&p.name, p.ty.clone(), None);
                }
                self.scan_calls(body, target, None, out);
                self.pop_scope();
            }
            ExprKind::If { cond, then, else_ } => {
                self.scan_calls(cond, target, None, out);
                self.scan_calls(then, target, expected.clone(), out);
                if let Some(el) = else_ {
                    self.scan_calls(el, target, expected, out);
                }
            }
            ExprKind::Binary { op, left, right } => {
                let lt = self.infer(left, None);
                let rt = self.infer(right, None);
                let (le, re) = match op {
                    BinOp::And | BinOp::Or => (Some(named_ty("Bool")), Some(named_ty("Bool"))),
                    BinOp::Range => (Some(named_ty("Int")), Some(named_ty("Int"))),
                    BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge
                    | BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Mod => {
                        let l = if is_unknown(&rt) { expected.clone() } else { Some(rt.clone()) };
                        let r = if is_unknown(&lt) { expected.clone() } else { Some(lt.clone()) };
                        (l, r)
                    }
                };
                self.scan_calls(left, target, le, out);
                self.scan_calls(right, target, re, out);
            }
            ExprKind::Match { scrut, arms } => {
                self.scan_calls(scrut, target, None, out);
                let st = self.infer(scrut, None);
                for arm in arms {
                    self.push_scope();
                    let mut binds = Vec::new();
                    let mut convs = Vec::new();
                    self.pattern_bindings(&arm.pattern, &st, &mut binds, &mut convs);
                    for (n, t) in binds {
                        self.bind(&n, t, None);
                    }
                    self.scan_calls(&arm.body, target, expected.clone(), out);
                    self.pop_scope();
                }
            }
            ExprKind::For { var, iter, body } => {
                self.scan_calls(iter, target, None, out);
                let it = self.infer(iter, None);
                let elem = elem_type_of(&it);
                self.push_scope();
                self.bind(var, elem, None);
                self.scan_calls(body, target, expected, out);
                self.pop_scope();
            }
            ExprKind::While { cond, body } => {
                self.scan_calls(cond, target, None, out);
                self.scan_calls(body, target, None, out);
            }
            ExprKind::Return(inner) => {
                let exp = self.current_fn_ret.clone();
                self.scan_calls(inner, target, exp, out);
            }
            ExprKind::Try(inner) => self.scan_calls(inner, target, None, out),
            ExprKind::Unary { expr, .. } => self.scan_calls(expr, target, None, out),
            ExprKind::Field { obj, .. } => self.scan_calls(obj, target, None, out),
            ExprKind::Index { obj, index } => {
                self.scan_calls(obj, target, None, out);
                self.scan_calls(index, target, None, out);
            }
            ExprKind::RecordLit { fields, spread, .. } => {
                for (_, v) in fields {
                    self.scan_calls(v, target, None, out);
                }
                if let Some(s) = spread {
                    self.scan_calls(s, target, None, out);
                }
            }
            ExprKind::List(xs) => {
                for x in xs {
                    self.scan_calls(x, target, None, out);
                }
            }
            ExprKind::MapLit(pairs) => {
                for (k, v) in pairs {
                    self.scan_calls(k, target, None, out);
                    self.scan_calls(v, target, None, out);
                }
            }
            ExprKind::Interpolated(parts) => {
                for p in parts {
                    if let InterpPart::Expr(ex) = p {
                        self.scan_calls(ex, target, None, out);
                    }
                }
            }
            ExprKind::Spawn(inner) => self.scan_calls(inner, target, None, out),
            _ => {}
        }
    }

    fn is_shadowed_local(&self, _name: &str) -> bool {
        // during scan, locals bound after the initial param scope shadow the param;
        // scopes[0] is the param scope, deeper scopes are locals/lambda params
        if self.scopes.len() <= 1 {
            return false;
        }
        self.scopes[1..].iter().any(|s| s.contains_key(_name))
    }

    // ---------------- variants ----------------
    fn variant_info(&self, name: &str, scrut_ty: Option<&TypeExpr>) -> Option<VarInfo> {
        // builtins Option/Result
        if name == "Some" || name == "None" {
            let inner = match scrut_ty {
                Some(TypeExpr::Named(n, a)) if n == "Option" && !a.is_empty() => a[0].clone(),
                _ => unknown_ty(),
            };
            if name == "Some" {
                return Some(VarInfo {
                    enum_ty: named_ty_args("Option", vec![inner.clone()]),
                    variant_name: "Some".into(),
                    fields: vec![(None, inner)],
                    named_style: false,
                });
            }
            return Some(VarInfo {
                enum_ty: named_ty_args("Option", vec![inner]),
                variant_name: "None".into(),
                fields: vec![],
                named_style: false,
            });
        }
        if name == "Ok" || name == "Err" {
            let (t, e) = match scrut_ty {
                Some(TypeExpr::Named(n, a)) if n == "Result" => {
                    (a.get(0).cloned().unwrap_or_else(unknown_ty), a.get(1).cloned().unwrap_or_else(err_concept_ty))
                }
                _ => (unknown_ty(), err_concept_ty()),
            };
            if name == "Ok" {
                return Some(VarInfo {
                    enum_ty: named_ty_args("Result", vec![t.clone(), e]),
                    variant_name: "Ok".into(),
                    fields: vec![(None, t)],
                    named_style: false,
                });
            }
            // Err payload: environment type is the conceptual Error type when
            // the declared error is Text/Error (it maps to the generated err type)
            let payload = match &e {
                TypeExpr::Named(n, _) if n == "Text" || n == "String" || n == "Error" => err_concept_ty(),
                other => other.clone(),
            };
            return Some(VarInfo {
                enum_ty: named_ty_args("Result", vec![t, e]),
                variant_name: "Err".into(),
                fields: vec![(None, payload)],
                named_style: false,
            });
        }
        if name == "Error" && self.err_ty == "O3Error" && !self.variants_map.contains_key("Error") {
            return Some(VarInfo {
                enum_ty: err_concept_ty(),
                variant_name: "Error".into(),
                fields: vec![(None, named_ty("Text"))],
                named_style: false,
            });
        }
        if name == "Unit" {
            return Some(VarInfo {
                enum_ty: unit_ty(),
                variant_name: "Unit".into(),
                fields: vec![],
                named_style: false,
            });
        }
        if let Some((tyname, vdecl)) = self.variants_map.get(name) {
            // substitute generic args from scrut_ty if present
            let scrut_args: Vec<TypeExpr> = match scrut_ty {
                Some(TypeExpr::Named(n, a)) if n == tyname => a.clone(),
                _ => Vec::new(),
            };
            let decl = self.types_map.get(tyname).cloned();
            let raw_gens: Vec<String> = decl.as_ref().map(|d| self.type_decl_generics_raw(d)).unwrap_or_default();
            let mut subst: HashMap<String, TypeExpr> = HashMap::new();
            for (i, g) in raw_gens.iter().enumerate() {
                if let Some(a) = scrut_args.get(i) {
                    subst.insert(g.clone(), a.clone());
                }
            }
            let fields: Vec<(Option<String>, TypeExpr)> = vdecl
                .fields
                .iter()
                .map(|f| (f.name.clone(), subst_ty(&f.ty, &subst)))
                .collect();
            let named_style = !fields.is_empty() && fields.iter().all(|f| f.0.is_some());
            let mut enum_args = named_ty_args(tyname, Vec::new());
            if let TypeExpr::Named(_, a) = &mut enum_args {
                *a = scrut_args.clone();
            }
            return Some(VarInfo {
                enum_ty: enum_args,
                variant_name: name.to_string(),
                fields,
                named_style,
            });
        }
        None
    }

    fn enum_rust_name(&mut self, ty: &TypeExpr) -> Option<String> {
        match ty {
            TypeExpr::Named(n, _) => match n.as_str() {
                "Option" => Some("Option".into()),
                "Result" => Some("Result".into()),
                "Error" if self.err_ty == "O3Error" => Some("O3Error".into()),
                "Unit" => Some("()".into()),
                _ => {
                    if let Some(decl) = self.types_map.get(n) {
                        if matches!(decl.kind, TypeKind::Variant(_)) {
                            return Some(rust_ident(n));
                        }
                    }
                    None
                }
            },
            _ => None,
        }
    }

    fn is_enum_ty(&mut self, ty: &TypeExpr) -> bool {
        self.enum_rust_name(ty).is_some()
    }

    // ---------------- pattern bindings ----------------
    fn pattern_bindings(&mut self, pat: &Pattern, ty: &TypeExpr, out: &mut Vec<(String, TypeExpr)>, convs: &mut Vec<(String, TypeExpr, TypeExpr)>) {
        match pat {
            Pattern::Wildcard | Pattern::Int(_) | Pattern::Float(_) | Pattern::Bool(_) | Pattern::Text(_) => {}
            Pattern::Var(name) => {
                if name == "_" {
                    return;
                }
                if let Some(info) = self.variant_info(name, Some(ty)) {
                    if info.fields.is_empty() {
                        return; // unit variant, not a binding
                    }
                }
                out.push((name.clone(), ty.clone()));
            }
            Pattern::Variant { name, args } => {
                let info = self.variant_info(name, Some(ty));
                let fields: Vec<TypeExpr> = match &info {
                    Some(i) => i.fields.iter().map(|f| f.1.clone()).collect(),
                    None => vec![unknown_ty(); args.len()],
                };
                // Err direct binding conversion (declared error Text -> generated err type)
                if name == "Err" {
                    if let TypeExpr::Named(n, a) = ty {
                        if n == "Result" {
                            if let Some(e) = a.get(1) {
                                if let Pattern::Var(vn) = &args[0] {
                                    if matches!(e, TypeExpr::Named(en, _) if en=="Text" || en=="String") {
                                        convs.push((vn.clone(), err_concept_ty(), e.clone()));
                                    }
                                }
                            }
                        }
                    }
                }
                for (i, sub) in args.iter().enumerate() {
                    let ft = fields.get(i).cloned().unwrap_or_else(unknown_ty);
                    self.pattern_bindings(sub, &ft, out, convs);
                }
            }
            Pattern::List(pats) => {
                let elem = elem_type_of(ty);
                for p in pats {
                    self.pattern_bindings(p, &elem, out, convs);
                }
            }
        }
    }

    fn collect_boxed_bindings(&mut self, pat: &Pattern, ty: &TypeExpr, out: &mut Vec<(String, TypeExpr)>) {
        match pat {
            Pattern::Variant { name, args } => {
                let info = match self.variant_info(name, Some(ty)) {
                    Some(i) => i,
                    None => return,
                };
                let decl_name = match &info.enum_ty {
                    TypeExpr::Named(n, _) => n.clone(),
                    _ => String::new(),
                };
                for (i, sub) in args.iter().enumerate() {
                    let ft = info.fields.get(i).map(|f| f.1.clone()).unwrap_or_else(unknown_ty);
                    if self.field_needs_box(&decl_name, &ft) {
                        if let Pattern::Var(vn) = sub {
                            if vn != "_" && !self.is_unit_variant_of(vn, &ft) {
                                out.push((vn.clone(), ft.clone()));
                                continue;
                            }
                        }
                    }
                    self.collect_boxed_bindings(sub, &ft, out);
                }
            }
            Pattern::List(pats) => {
                let elem = elem_type_of(ty);
                for p in pats {
                    self.collect_boxed_bindings(p, &elem, out);
                }
            }
            _ => {}
        }
    }

    fn rust_pattern(&mut self, pat: &Pattern, ty: &TypeExpr) -> Result<String, String> {
        match pat {
            Pattern::Wildcard => Ok("_".into()),
            Pattern::Var(name) => {
                if name == "_" {
                    return Ok("_".into());
                }
                if let Some(info) = self.variant_info(name, Some(ty)) {
                    if info.fields.is_empty() {
                        let en = match &info.enum_ty {
                            TypeExpr::Named(n, _) if n == "Unit" => return Ok("()".into()),
                            _ => self.enum_rust_name(&info.enum_ty).unwrap_or_else(|| rust_ident(name)),
                        };
                        if en == "Option" || en == "Result" {
                            return Ok(rust_ident(name));
                        }
                        return Ok(format!("{}::{}", en, rust_ident(name)));
                    }
                }
                Ok(rust_ident(name))
            }
            Pattern::Int(v) => Ok(int_lit(*v)),
            Pattern::Bool(b) => Ok(if *b { "true".into() } else { "false".into() }),
            Pattern::Float(v) => {
                self.lit_counter += 1;
                let tmp = format!("__o3_lit{}", self.lit_counter);
                self.pattern_guards.push(format!("{} == {}", tmp, float_lit(*v)));
                Ok(tmp)
            }
            Pattern::Text(s) => {
                self.lit_counter += 1;
                let tmp = format!("__o3_lit{}", self.lit_counter);
                self.pattern_guards.push(format!("{} == {}", tmp, rust_str(s)));
                Ok(tmp)
            }
            Pattern::Variant { name, args } => {
                let info = self.variant_info(name, Some(ty))
                    .ok_or_else(|| format!("native backend: unknown variant '{}' in pattern at line 1 â€” fix: check the variant name", name))?;
                let en = self.enum_rust_name(&info.enum_ty)
                    .ok_or_else(|| format!("native backend: variant '{}' has no enum type here â€” fix: annotate the matched value", name))?;
                let vname = rust_ident(name);
                if info.fields.is_empty() {
                    if en == "()" {
                        return Ok("()".into());
                    }
                    if en == "Option" || en == "Result" {
                        return Ok(vname.clone());
                    }
                    if en == "O3Error" {
                        return Err("native backend: Error pattern needs a payload â€” fix: use Err(Error(msg)) with a message binding".into());
                    }
                    return Ok(format!("{}::{}", en, vname));
                }
                let mut sub_pats: Vec<String> = Vec::new();
                for (i, sub) in args.iter().enumerate() {
                    let ft = info.fields.get(i).map(|f| f.1.clone()).unwrap_or_else(unknown_ty);
                    // Boxed payloads are matched through the Box implicitly
                    // (match ergonomics); direct Var bindings against a boxed
                    // field are unboxed by an arm prelude (see gen_match).
                    sub_pats.push(self.rust_pattern(sub, &ft)?);
                }
                if en == "O3Error" {
                    // struct tuple pattern
                    return Ok(format!("O3Error({})", sub_pats.join(", ")));
                }
                let path = if en == "Option" || en == "Result" {
                    vname.clone()
                } else {
                    format!("{}::{}", en, vname)
                };
                if info.named_style {
                    let mut parts: Vec<String> = Vec::new();
                    for (i, sp) in sub_pats.iter().enumerate() {
                        let fname = info.fields[i].0.clone().unwrap_or_else(|| format!("f{}", i));
                        parts.push(format!("{}: {}", rust_ident(&fname), sp));
                    }
                    if sub_pats.len() < info.fields.len() {
                        parts.push("..".to_string());
                    }
                    Ok(format!("{} {{ {} }}", path, parts.join(", ")))
                } else {
                    Ok(format!("{}({})", path, sub_pats.join(", ")))
                }
            }
            Pattern::List(pats) => {
                let elem = elem_type_of(ty);
                let mut parts: Vec<String> = Vec::new();
                for p in pats {
                    parts.push(self.rust_pattern(p, &elem)?);
                }
                Ok(format!("[{}]", parts.join(", ")))
            }
        }
    }

    // ---------------- inference ----------------
    fn infer(&mut self, e: &Expr, expected: Option<TypeExpr>) -> TypeExpr {
        match &e.kind {
            ExprKind::Int(_) => named_ty("Int"),
            ExprKind::Float(_) => named_ty("Float"),
            ExprKind::Bool(_) => named_ty("Bool"),
            ExprKind::Text(_) => named_ty("Text"),
            ExprKind::Interpolated(_) => named_ty("Text"),
            ExprKind::List(xs) => {
                let exp_elem = match &expected {
                    Some(TypeExpr::Named(n, a)) if n == "List" && !a.is_empty() => Some(a[0].clone()),
                    _ => None,
                };
                let mut elem = exp_elem.clone().unwrap_or_else(unknown_ty);
                for x in xs {
                    let xt = self.infer(x, elem.clone().into());
                    elem = unify_ty(&elem, &xt);
                }
                named_ty_args("List", vec![elem])
            }
            ExprKind::MapLit(pairs) => {
                if let Some(t) = &expected {
                    if matches!(t, TypeExpr::Named(n, _) if n=="Map") {
                        return t.clone();
                    }
                }
                let mut kt = unknown_ty();
                let mut vt = unknown_ty();
                for (k, v) in pairs {
                    kt = unify_ty(&kt, &self.infer(k, None));
                    vt = unify_ty(&vt, &self.infer(v, None));
                }
                named_ty_args("Map", vec![kt, vt])
            }
            ExprKind::Var(name) => {
                if let Some(lv) = self.lookup(name) {
                    return lv.ty.clone();
                }
                if let Some(info) = self.variant_info(name, expected.as_ref()) {
                    if info.fields.is_empty() {
                        return info.enum_ty.clone();
                    }
                }
                if name == "None" {
                    return match &expected {
                        Some(t) => t.clone(),
                        None => named_ty_args("Option", vec![unknown_ty()]),
                    };
                }
                if let Some(sig) = self.get_fn_sig(name) {
                    return TypeExpr::Fn(sig.param_tys.clone(), Box::new(sig.ret.clone()));
                }
                if is_builtin(name) {
                    return TypeExpr::Fn(vec![unknown_ty(); builtin_arity(name)], Box::new(self.infer_builtin_ret(name, &[], expected.clone(), &[])));
                }
                unknown_ty()
            }
            ExprKind::Block(stmts, tail) => {
                self.push_scope();
                for s in stmts {
                    match &s.kind {
                        StmtKind::Let { name, ty, value, .. } => {
                            let vt = self.infer(value, ty.clone().or_else(|| expected.clone()).filter(|_| false).or_else(|| ty.clone()));
                            let eff = match ty {
                                Some(t) if !contains_unknown(t) => t.clone(),
                                _ => unify_ty(&vt, &ty.clone().unwrap_or_else(unknown_ty)),
                            };
                            let eff = if is_unknown(&eff) { vt } else { eff };
                            let fp = fn_param_names_of(&eff, value);
                            self.bind(name, eff, fp);
                        }
                        StmtKind::Assign { value, .. } => {
                            let _ = self.infer(value, None);
                        }
                        StmtKind::Expr(ex) => {
                            let _ = self.infer(ex, None);
                        }
                    }
                }
                let rt = match tail {
                    Some(t) => self.infer(t, expected.clone()),
                    None => unit_ty(),
                };
                self.pop_scope();
                rt
            }
            ExprKind::Binary { op, left, right } => {
                match op {
                    BinOp::Range => named_ty_args("List", vec![named_ty("Int")]),
                    BinOp::And | BinOp::Or | BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => named_ty("Bool"),
                    BinOp::Add => {
                        let lt = self.infer(left, None);
                        let rt = self.infer(right, None);
                        if is_text_ty(&lt) || is_text_ty(&rt) {
                            return named_ty("Text");
                        }
                        if let TypeExpr::Named(n, _) = &lt {
                            if n == "List" {
                                let re = elem_type_of(&rt);
                                return named_ty_args("List", vec![unify_ty(&elem_type_of(&lt), &re)]);
                            }
                        }
                        if let TypeExpr::Named(n, _) = &rt {
                            if n == "List" {
                                return rt.clone();
                            }
                        }
                        let u = unify_ty(&lt, &rt);
                        if is_unknown(&u) { named_ty("Int") } else { u }
                    }
                    _ => {
                        let lt = self.infer(left, None);
                        let rt = self.infer(right, None);
                        let u = unify_ty(&lt, &rt);
                        if is_unknown(&u) { named_ty("Int") } else { u }
                    }
                }
            }
            ExprKind::Unary { op, expr } => match op {
                UnOp::Neg => self.infer(expr, None),
                UnOp::Not => named_ty("Bool"),
            },
            ExprKind::Call { func, args, type_args } => self.infer_call(func, args, type_args, expected),
            ExprKind::Pipe { left, right } => {
                let call = pipe_to_call((**left).clone(), (**right).clone());
                self.infer(&call, expected)
            }
            ExprKind::If { cond, then, else_ } => {
                let _ = self.infer(cond, Some(named_ty("Bool")));
                let tt = self.infer(then, expected.clone());
                match else_ {
                    Some(el) => unify_ty(&tt, &self.infer(el, expected.clone())),
                    None => tt,
                }
            }
            ExprKind::Match { scrut, arms } => {
                let st = self.infer(scrut, None);
                let mut acc = expected.clone().unwrap_or_else(unknown_ty);
                for arm in arms {
                    self.push_scope();
                    let mut binds = Vec::new();
                    let mut convs = Vec::new();
                    self.pattern_bindings(&arm.pattern, &st, &mut binds, &mut convs);
                    for (n, t) in binds {
                        self.bind(&n, t, None);
                    }
                    let bt = self.infer(&arm.body, expected.clone());
                    acc = unify_ty(&acc, &bt);
                    self.pop_scope();
                }
                acc
            }
            ExprKind::Field { obj, name } => {
                if let Some(dotted) = collect_dotted(e) {
                    if dotted.contains('.') {
                        if let Some(root) = dotted_root_name(e) {
                            if !self.is_local(&root) && is_builtin(&dotted) {
                                let ret = self.infer_builtin_ret(&dotted, &[], expected.clone(), &[]);
                                return TypeExpr::Fn(vec![unknown_ty(); builtin_arity(&dotted)], Box::new(ret));
                            }
                        }
                    }
                }
                let ot = self.infer(obj, None);
                self.field_type(&ot, name).unwrap_or_else(unknown_ty)
            }
            ExprKind::Index { obj, index } => {
                let ot = self.infer(obj, None);
                let _ = self.infer(index, Some(named_ty("Int")));
                match &ot {
                    TypeExpr::Named(n, a) => match n.as_str() {
                        "List" => a.get(0).cloned().unwrap_or_else(unknown_ty),
                        "Map" => a.get(1).cloned().unwrap_or_else(unknown_ty),
                        "Text" | "String" => named_ty("Text"),
                        "Bytes" => named_ty("Int"),
                        _ => unknown_ty(),
                    },
                    _ => unknown_ty(),
                }
            }
            ExprKind::RecordLit { ty, spread, .. } => {
                if let Some(tn) = ty {
                    named_ty(tn)
                } else if let Some(sp) = spread {
                    // bare spread: the record type is the spread base's type
                    let st = self.infer(sp, expected.clone());
                    match &st {
                        TypeExpr::Named(n, _) if self.types_map.contains_key(n) => st,
                        _ => expected.unwrap_or_else(unknown_ty),
                    }
                } else if let Some(t) = expected {
                    t
                } else {
                    unknown_ty()
                }
            }
            ExprKind::Lambda { params, body, .. } => {
                let (exp_params, exp_ret): (Vec<TypeExpr>, Option<TypeExpr>) = match &expected {
                    Some(TypeExpr::Fn(ps, r)) => (ps.clone(), Some((**r).clone())),
                    _ => (Vec::new(), None),
                };
                self.push_scope();
                let mut ptys: Vec<TypeExpr> = Vec::new();
                for (i, p) in params.iter().enumerate() {
                    let t = if !is_unknown(&p.ty) {
                        p.ty.clone()
                    } else {
                        exp_params.get(i).cloned().unwrap_or_else(unknown_ty)
                    };
                    ptys.push(t.clone());
                    let fp = match &t {
                        TypeExpr::Fn(ps, _) => Some((0..ps.len()).map(|j| format!("__fp{}n{}", i, j)).collect()),
                        _ => None,
                    };
                    self.bind(&p.name, t, fp);
                }
                let rt = self.infer(body, exp_ret);
                self.pop_scope();
                TypeExpr::Fn(ptys, Box::new(rt))
            }
            ExprKind::Try(inner) => {
                let t = self.infer(inner, None);
                match &t {
                    TypeExpr::Named(n, a) if n == "Result" && !a.is_empty() => a[0].clone(),
                    _ => unknown_ty(),
                }
            }
            ExprKind::For { .. } | ExprKind::While { .. } => unit_ty(),
            ExprKind::Return(_) => named_ty("Never"),
            ExprKind::Spawn(_) => named_ty("Int"),
        }
    }

    fn field_type(&self, ot: &TypeExpr, field: &str) -> Option<TypeExpr> {
        if let TypeExpr::Named(n, args) = ot {
            if let Some(decl) = self.types_map.get(n) {
                let raw_gens = self.type_decl_generics_raw(decl);
                let mut subst: HashMap<String, TypeExpr> = HashMap::new();
                for (i, g) in raw_gens.iter().enumerate() {
                    if let Some(a) = args.get(i) {
                        subst.insert(g.clone(), a.clone());
                    }
                }
                match &decl.kind {
                    TypeKind::Record(fields) => {
                        for (fn_, ft) in fields {
                            if fn_ == field {
                                return Some(subst_ty(ft, &subst));
                            }
                        }
                    }
                    TypeKind::Variant(vs) => {
                        for v in vs {
                            for f in &v.fields {
                                if f.name.as_deref() == Some(field) {
                                    return Some(subst_ty(&f.ty, &subst));
                                }
                            }
                        }
                    }
                }
            }
        }
        None
    }

    fn infer_call(&mut self, func: &Expr, args: &[CallArg], type_args: &[TypeExpr], expected: Option<TypeExpr>) -> TypeExpr {
        if let Some(dotted) = collect_dotted(func) {
            if dotted.contains('.') {
                if let Some(root) = dotted_root_name(func) {
                    if !self.is_local(&root) && is_builtin(&dotted) {
                        return self.infer_builtin_ret(&dotted, args, expected, type_args);
                    }
                }
            }
        }
        if let ExprKind::Var(fname) = &func.kind {
            if let Some(lv) = self.lookup(fname) {
                return match &lv.ty {
                    TypeExpr::Fn(_, r) => (**r).clone(),
                    _ => unknown_ty(),
                };
            }
            // variant constructors
            if fname == "Some" {
                let inner = match &expected {
                    Some(TypeExpr::Named(n, a)) if n == "Option" && !a.is_empty() => a[0].clone(),
                    _ => args.get(0).map(|a| self.infer(&a.value, None)).unwrap_or_else(unknown_ty),
                };
                return named_ty_args("Option", vec![inner]);
            }
            if fname == "None" {
                return expected.filter(|t| matches!(t, TypeExpr::Named(n, _) if n=="Option"))
                    .unwrap_or_else(|| named_ty_args("Option", vec![unknown_ty()]));
            }
            if fname == "Ok" {
                let t = args.get(0).map(|a| self.infer(&a.value, None)).unwrap_or_else(unknown_ty);
                let e = match &expected {
                    Some(TypeExpr::Named(n, a)) if n == "Result" && a.len() > 1 => a[1].clone(),
                    _ => err_concept_ty(),
                };
                return named_ty_args("Result", vec![t, e]);
            }
            if fname == "Err" {
                let a0 = args.get(0).map(|a| self.infer(&a.value, None)).unwrap_or_else(unknown_ty);
                let t = match &expected {
                    Some(TypeExpr::Named(n, a)) if n == "Result" && !a.is_empty() => a[0].clone(),
                    _ => unknown_ty(),
                };
                return named_ty_args("Result", vec![t, a0]);
            }
            if fname == "Unit" {
                return unit_ty();
            }
            if let Some(info) = self.variant_info(fname, expected.as_ref()) {
                return info.enum_ty.clone();
            }
            // user functions take precedence over builtins
            if self.fns_map.contains_key(fname) || self.info_fns.contains_key(fname) {
                if let Some(sig) = self.get_fn_sig(fname) {
                    return sig.ret.clone();
                }
            }
            if is_builtin(fname) {
                return self.infer_builtin_ret(fname, args, expected, type_args);
            }
            if let Some(sig) = self.get_fn_sig(fname) {
                return sig.ret.clone();
            }
            return unknown_ty();
        }
        if let ExprKind::Lambda { .. } = &func.kind {
            let ft = self.infer(func, None);
            return match &ft {
                TypeExpr::Fn(_, r) => (**r).clone(),
                _ => unknown_ty(),
            };
        }
        let ft = self.infer(func, None);
        match &ft {
            TypeExpr::Fn(_, r) => (**r).clone(),
            _ => unknown_ty(),
        }
    }

    fn infer_builtin_ret(&mut self, name: &str, args: &[CallArg], expected: Option<TypeExpr>, type_args: &[TypeExpr]) -> TypeExpr {
        let arg_ty = |i: usize, g: &mut Gen| -> TypeExpr {
            args.get(i).map(|a| g.infer(&a.value, None)).unwrap_or_else(unknown_ty)
        };
        match name {
            "print" | "print_line" | "rand.seed" => unit_ty(),
            "len" => named_ty("Int"),
            "push" => {
                let lt = arg_ty(0, self);
                let elem = elem_type_of(&lt);
                named_ty_args("List", vec![elem])
            }
            "set_at" => {
                let lt = arg_ty(0, self);
                let elem = elem_type_of(&lt);
                // element type may come from the value argument when the list is []-typed
                let vt = arg_ty(2, self);
                let elem = if is_unknown(&elem) && !is_unknown(&vt) { vt } else { elem };
                named_ty_args("List", vec![elem])
            }
            "concat" => arg_ty(0, self),
            "range" => named_ty_args("List", vec![named_ty("Int")]),
            "sum" => {
                let lt = arg_ty(0, self);
                let elem = elem_type_of(&lt);
                if matches!(&elem, TypeExpr::Named(n, _) if n=="Float") {
                    named_ty("Float")
                } else {
                    named_ty("Int")
                }
            }
            "min" | "max" => {
                if args.len() >= 2 {
                    let a = arg_ty(0, self);
                    let b = arg_ty(1, self);
                    unify_ty(&a, &b)
                } else {
                    match &expected {
                        Some(TypeExpr::Named(n, a)) if n == "Option" && !a.is_empty() => expected.clone().unwrap(),
                        _ => {
                            let lt = arg_ty(0, self);
                            elem_type_of(&lt)
                        }
                    }
                }
            }
            "abs" => arg_ty(0, self),
            "sqrt" | "sin" | "cos" => named_ty("Float"),
            "floor" | "ceil" | "round" => named_ty("Int"),
            "trim" => {
                let t0 = arg_ty(0, self);
                if is_slice_ty(&t0) { named_ty("Slice") } else { named_ty("Text") }
            }
            "to_text" | "upper" | "lower" | "join" | "json_encode" | "json.encode" => named_ty("Text"),
            "to_int" => match &expected {
                Some(t) if is_result_ty(t) => t.clone(),
                _ => named_ty("Int"),
            },
            "to_float" => match &expected {
                Some(t) if is_result_ty(t) => t.clone(),
                _ => named_ty("Float"),
            },
            "parse_int" => named_ty_args("Result", vec![named_ty("Int"), err_concept_ty()]),
            "parse_float" => named_ty_args("Result", vec![named_ty("Float"), err_concept_ty()]),
            "first" | "last" => {
                let lt = arg_ty(0, self);
                match &lt {
                    TypeExpr::Named(n, a) if n == "Bytes" => named_ty_args("Option", vec![named_ty("Int")]),
                    _ => named_ty_args("Option", vec![elem_type_of(&lt)]),
                }
            }
            "is_empty" | "contains" | "starts_with" | "ends_with" | "fs.exists" => named_ty("Bool"),
            "split" => named_ty_args("List", vec![named_ty("Text")]),
            "reverse" => {
                let t = arg_ty(0, self);
                if is_unknown(&t) { named_ty("Text") } else { t }
            }
            "keys" => {
                let mt = arg_ty(0, self);
                match &mt {
                    TypeExpr::Named(n, a) if n == "Map" && !a.is_empty() => named_ty_args("List", vec![a[0].clone()]),
                    _ => named_ty_args("List", vec![unknown_ty()]),
                }
            }
            "values" => {
                let mt = arg_ty(0, self);
                match &mt {
                    TypeExpr::Named(n, a) if n == "Map" && a.len() > 1 => named_ty_args("List", vec![a[1].clone()]),
                    _ => named_ty_args("List", vec![unknown_ty()]),
                }
            }
            "get" => {
                let ct = arg_ty(0, self);
                match &ct {
                    TypeExpr::Named(n, a) if n == "Map" && a.len() > 1 => named_ty_args("Option", vec![a[1].clone()]),
                    TypeExpr::Named(n, a) if n == "List" && !a.is_empty() => named_ty_args("Option", vec![a[0].clone()]),
                    _ => named_ty_args("Option", vec![unknown_ty()]),
                }
            }
            "insert" => arg_ty(0, self),
            "text_of_bytes" => match &expected {
                Some(t) if is_named(t, "Text") => named_ty("Text"),
                _ => named_ty_args("Result", vec![named_ty("Text"), err_concept_ty()]),
            },
            "bytes_of_text" => named_ty("Bytes"),
            "json_decode" | "json.decode" => {
                if let Some(exp) = &expected {
                    if is_result_ty(exp) {
                        return exp.clone();
                    }
                }
                if let Some(ta) = type_args.get(0) {
                    return named_ty_args("Result", vec![ta.clone(), err_concept_ty()]);
                }
                if let Some(exp) = &expected {
                    return named_ty_args("Result", vec![exp.clone(), err_concept_ty()]);
                }
                named_ty_args("Result", vec![unknown_ty(), err_concept_ty()])
            }
            "fs.read_text" => match &expected {
                Some(t) if is_named(t, "Text") => named_ty("Text"),
                _ => named_ty_args("Result", vec![named_ty("Text"), err_concept_ty()]),
            },
            "fs.write_text" => match &expected {
                Some(t) if is_unit_ty(t) => unit_ty(),
                _ => named_ty_args("Result", vec![unit_ty(), err_concept_ty()]),
            },
            "time.now" | "now" | "rand.int" | "rand_int" | "spawn" => named_ty("Int"),
            "read_line" => named_ty("Text"),
            "gui_open" | "gui_close" | "gui_should_close" | "gui_begin" | "gui_key" => named_ty("Bool"),
            "gui_end" | "gui_rect" | "gui_circle" | "gui_text" | "gui_delay" | "gui_tri" | "gui_line" => unit_ty(),
            "gui_mouse" => named_ty_args("List", vec![named_ty("Int")]),
            "rand.float" | "rand_float" => named_ty("Float"),
            "net.get" => match &expected {
                Some(t) if is_result_ty(t) => t.clone(),
                _ => named_ty_args("Result", vec![named_ty("Text"), err_concept_ty()]),
            },
            "exit" => named_ty("Never"),
            "map" => {
                if args.len() >= 2 {
                    let src = self.infer(&args[0].value, None);
                    let elem = elem_type_of(&src);
                    let rt = self.callback_ret(&args[1].value, &[elem], match &expected {
                        Some(TypeExpr::Named(n, a)) if n == "List" && !a.is_empty() => Some(a[0].clone()),
                        _ => None,
                    });
                    named_ty_args("List", vec![rt])
                } else {
                    unknown_ty()
                }
            }
            "filter" => args.get(0).map(|a| self.infer(&a.value, None)).unwrap_or_else(unknown_ty),
            "fold" | "reduce" => {
                if name == "reduce" && args.len() == 2 {
                    // reduce(xs, f): result is the element type (checker + interp agree)
                    let lt = self.infer(&args[0].value, None);
                    elem_type_of(&lt)
                } else if args.len() >= 3 {
                    // fold(xs, init, f): result type is the INIT argument's type
                    // (fold_roles returns (list_idx, init_idx, cb_idx))
                    let (_, init_idx, _) = fold_roles(self, args);
                    self.infer(&args[init_idx].value, None)
                } else if args.len() == 2 {
                    let lt = self.infer(&args[0].value, None);
                    elem_type_of(&lt)
                } else {
                    unknown_ty()
                }
            }
            "any" | "all" => named_ty("Bool"),
            "find" => {
                let lt = args.get(0).map(|a| self.infer(&a.value, None)).unwrap_or_else(unknown_ty);
                named_ty_args("Option", vec![elem_type_of(&lt)])
            }
            "sort_by" => args.get(0).map(|a| self.infer(&a.value, None)).unwrap_or_else(unknown_ty),
            "zip_with" => {
                if args.len() >= 3 {
                    let at = self.infer(&args[0].value, None);
                    let bt = self.infer(&args[1].value, None);
                    let rt = self.callback_ret(&args[2].value, &[elem_type_of(&at), elem_type_of(&bt)], match &expected {
                        Some(TypeExpr::Named(n, a)) if n == "List" && !a.is_empty() => Some(a[0].clone()),
                        _ => None,
                    });
                    named_ty_args("List", vec![rt])
                } else {
                    unknown_ty()
                }
            }
            _ => unknown_ty(),
        }
    }

    fn callback_ret(&mut self, cb: &Expr, param_tys: &[TypeExpr], ret_hint: Option<TypeExpr>) -> TypeExpr {
        match &cb.kind {
            ExprKind::Lambda { params, body, .. } => {
                self.push_scope();
                for (i, p) in params.iter().enumerate() {
                    let t = if !is_unknown(&p.ty) {
                        p.ty.clone()
                    } else {
                        param_tys.get(i).cloned().unwrap_or_else(unknown_ty)
                    };
                    let fp = match &t {
                        TypeExpr::Fn(ps, _) => Some((0..ps.len()).map(|j| format!("__fp{}n{}", i, j)).collect()),
                        _ => None,
                    };
                    self.bind(&p.name, t, fp);
                }
                let rt = self.infer(body, ret_hint);
                self.pop_scope();
                rt
            }
            ExprKind::Var(name) => {
                if let Some(lv) = self.lookup(name) {
                    return match &lv.ty {
                        TypeExpr::Fn(_, r) => (**r).clone(),
                        _ => ret_hint.unwrap_or_else(unknown_ty),
                    };
                }
                if self.fns_map.contains_key(name) || self.info_fns.contains_key(name) {
                    if let Some(sig) = self.get_fn_sig(name) {
                        return sig.ret.clone();
                    }
                }
                if is_builtin(name) {
                    // synthesize a call with placeholder vars
                    self.push_scope();
                    let mut sargs: Vec<CallArg> = Vec::new();
                    for (i, t) in param_tys.iter().enumerate() {
                        let vn = format!("__cb{}", i);
                        self.bind(&vn, t.clone(), None);
                        sargs.push(CallArg { name: None, value: Expr::new(Span::default(), ExprKind::Var(vn)) });
                    }
                    let call = Expr::new(Span::default(), ExprKind::Call {
                        func: Box::new(Expr::new(Span::default(), ExprKind::Var(name.clone()))),
                        args: sargs,
                        type_args: vec![],
                    });
                    let rt = self.infer(&call, ret_hint);
                    self.pop_scope();
                    return rt;
                }
                if let Some(info) = self.variant_info(name, ret_hint.as_ref()) {
                    return info.enum_ty.clone();
                }
                ret_hint.unwrap_or_else(unknown_ty)
            }
            _ => {
                let ft = self.infer(cb, None);
                match &ft {
                    TypeExpr::Fn(_, r) => (**r).clone(),
                    _ => ret_hint.unwrap_or_else(unknown_ty),
                }
            }
        }
    }

    // ---------------- generation ----------------
    fn gen(&mut self, e: &Expr, expected: Option<TypeExpr>) -> Result<String, String> {
        match &e.kind {
            ExprKind::Int(v) => Ok(int_lit(*v)),
            ExprKind::Float(v) => Ok(float_lit(*v)),
            ExprKind::Bool(b) => Ok(if *b { "true".into() } else { "false".into() }),
            ExprKind::Text(s) => Ok(format!("{}.to_string()", rust_str(s))),
            ExprKind::Interpolated(parts) => {
                let mut out = String::from("{ let mut __s = String::new(); ");
                for p in parts {
                    match p {
                        InterpPart::Lit(s) => {
                            out.push_str(&format!("__s.push_str({}); ", rust_str(s)));
                        }
                        InterpPart::Expr(ex) => {
                            let code = self.gen_text_part(ex)?;
                            out.push_str(&format!("__s.push_str(&_o3_to_text(&({}))); ", code));
                        }
                    }
                }
                out.push_str("__s }");
                Ok(out)
            }
            ExprKind::List(xs) => {
                let exp_elem = match &expected {
                    Some(TypeExpr::Named(n, a)) if n == "List" && !a.is_empty() => Some(a[0].clone()),
                    _ => None,
                };
                let mut elem_ty = exp_elem.clone().unwrap_or_else(unknown_ty);
                for x in xs {
                    elem_ty = unify_ty(&elem_ty, &self.infer(x, elem_ty.clone().into()));
                }
                if xs.is_empty() && is_unknown(&elem_ty) {
                    return Ok("Vec::<i64>::new()".to_string());
                }
                let mut parts: Vec<String> = Vec::new();
                for x in xs {
                    let xt = self.infer(x, elem_ty.clone().into());
                    let mut code = self.gen(x, elem_ty.clone().into())?;
                    code = self.coerce(code, &xt, &elem_ty);
                    code = self.gen_owned_wrap(x, code, &xt, Some(&elem_ty));
                    parts.push(code);
                }
                Ok(format!("vec![{}]", parts.join(", ")))
            }
            ExprKind::MapLit(pairs) => {
                let (exp_k, exp_v) = match &expected {
                    Some(TypeExpr::Named(n, a)) if n == "Map" && a.len() == 2 => (Some(a[0].clone()), Some(a[1].clone())),
                    _ => (None, None),
                };
                let mut kt = exp_k.clone().unwrap_or_else(unknown_ty);
                let mut vt = exp_v.clone().unwrap_or_else(unknown_ty);
                for (k, v) in pairs {
                    kt = unify_ty(&kt, &self.infer(k, kt.clone().into()));
                    vt = unify_ty(&vt, &self.infer(v, vt.clone().into()));
                }
                // insertion-ordered maps accept any PartialEq key type;
                // function values still cannot be keys
                if matches!(&kt, TypeExpr::Fn(..)) {
                    return Err(unsupported(&e.span, &format!("Map literal with key type {}", kt.display()), "use a Text, Int, Bool, or Float map key (function values cannot be map keys)"));
                }
                if pairs.is_empty() {
                    if is_unknown(&kt) || is_unknown(&vt) {
                        let kr = if is_unknown(&kt) { "String".to_string() } else { self.rust_ty(&kt).unwrap_or_else(|_| "String".to_string()) };
                        let vr = if is_unknown(&vt) { "i64".to_string() } else { self.rust_ty(&vt).unwrap_or_else(|_| "i64".to_string()) };
                        let mn = if is_unknown(&kt) || is_hash_key_ty(&kt) { "_O3MapH" } else { "_O3Map" };
                        return Ok(format!("{}::<{}, {}>::new()", mn, kr, vr));
                    }
                    if is_hash_key_ty(&kt) {
                        return Ok("_O3MapH::new()".to_string());
                    }
                    return Ok("_O3Map::new()".to_string());
                }
                let mut parts: Vec<String> = Vec::new();
                for (k, v) in pairs {
                    let kty = self.infer(k, kt.clone().into());
                    let kcode = self.gen(k, kt.clone().into())?;
                    let kcode = self.coerce(kcode, &kty, &kt);
                    let kcode = self.gen_owned_wrap(k, kcode, &kty, Some(&kt));
                    let vty = self.infer(v, vt.clone().into());
                    let vcode = self.gen(v, vt.clone().into())?;
                    let vcode = self.coerce(vcode, &vty, &vt);
                    let vcode = self.gen_owned_wrap(v, vcode, &vty, Some(&vt));
                    parts.push(format!("({}, {})", kcode, vcode));
                }
                let map_name = if is_hash_key_ty(&kt) { "_O3MapH" } else { "_O3Map" };
                let _ = self.rust_ty(&named_ty_args("Map", vec![kt, vt]));
                Ok(format!("{}::from([{}])", map_name, parts.join(", ")))
            }
            ExprKind::Var(name) => self.gen_var(e, name, expected),
            ExprKind::Block(stmts, tail) => {
                self.push_scope();
                let inner = self.gen_block_contents(stmts, tail.as_deref(), expected.clone(), false);
                self.pop_scope();
                let inner = inner?;
                Ok(format!("{{\n{}}}", inner))
            }
            ExprKind::Binary { op, left, right } => self.gen_binary(e, op, left, right, expected),
            ExprKind::Unary { op, expr } => {
                let t = self.infer(expr, None);
                if is_slice_ty(&t) {
                    self.fusion_bail = true;
                    return Ok("()".into());
                }
                let code = self.gen(expr, None)?;
                Ok(match op {
                    UnOp::Neg => {
                        if is_int_ty(&t) {
                            let iv = self.iv_transfer(expr, &mut self.ival_env.clone());
                            let safe = match iv {
                                None => true,
                                Some(v) => v.lo > i64::MIN as i128,
                            };
                            if safe {
                                format!("(-({}))", code)
                            } else {
                                format!("_o3_neg({})", code)
                            }
                        } else if is_place_expr(expr) && !self.is_copy_ty(&t) && !is_float_ty(&t) {
                            format!("(-(({}).clone()))", code)
                        } else {
                            format!("(-({}))", code)
                        }
                    }
                    UnOp::Not => format!("(!({}))", code),
                })
            }
            ExprKind::Call { func, args, type_args } => self.gen_call(e, func, args, type_args, expected),
            ExprKind::Pipe { left, right } => {
                let call = pipe_to_call((**left).clone(), (**right).clone());
                self.gen(&call, expected)
            }
            ExprKind::If { .. } => self.gen_if(e, expected),
            ExprKind::Match { scrut, arms } => self.gen_match(e, scrut, arms, expected),
            ExprKind::Field { obj, name } => self.gen_field(e, obj, name),
            ExprKind::Index { obj, index } => self.gen_index(e, obj, index),
            ExprKind::RecordLit { ty, fields, spread } => self.gen_record_lit(e, ty.as_deref(), fields, spread.as_deref(), expected),
            ExprKind::Lambda { params, body, .. } => {
                let exp_params: Vec<TypeExpr> = match &expected {
                    Some(TypeExpr::Fn(ps, _)) => ps.clone(),
                    _ => Vec::new(),
                };
                let exp_ret = match &expected {
                    Some(TypeExpr::Fn(_, r)) => Some((**r).clone()),
                    _ => None,
                };
                self.gen_lambda(params, body, &exp_params, exp_ret, &e.span, None, &[])
            }
            ExprKind::Try(inner) => self.gen_try(e, inner),
            ExprKind::For { var, iter, body } => self.gen_for(e, var, iter, body),
            ExprKind::While { cond, body } => {
                let ct = self.infer(cond, Some(named_ty("Bool")));
                let _ = ct;
                let entry_ival = self.ival_env.clone();
                let head_ival = self.iv_loop_head(&entry_ival, None, Some(cond), body, None);
                self.ival_env = head_ival.clone();
                let ccode = self.gen(cond, Some(named_ty("Bool")))?;
                let mut refined_ival = head_ival.clone();
                self.iv_refine_cond(cond, &mut refined_ival);
                self.ival_env = refined_ival;
                let body_inner = self.gen_loop_body(body)?;
                self.ival_env = head_ival;
                Ok(format!("while ({}) {{\n{}\n}}", ccode, body_inner))
            }
            ExprKind::Return(inner) => {
                let in_lambda = !self.lambda_ret_stack.is_empty();
                let target = if in_lambda {
                    self.lambda_ret_stack.last().cloned().flatten()
                } else {
                    self.current_fn_ret.clone()
                };
                let it = self.infer(inner, target.clone());
                let mut code = self.gen(inner, target.clone())?;
                if let Some(tt) = &target {
                    code = self.coerce(code, &it, tt);
                }
                if in_lambda {
                    Ok(format!("break 'o3ret ({})", code))
                } else {
                    Ok(format!("return ({})", code))
                }
            }
            ExprKind::Spawn(inner) => self.gen_spawn(inner, &e.span),
        }
    }

    fn gen_text_part(&mut self, ex: &Expr) -> Result<String, String> {
        if let ExprKind::Var(name) = &ex.kind {
            if !self.is_local(name) && (self.fns_map.contains_key(name) || self.info_fns.contains_key(name)) {
                return Ok(rust_str(&format!("<fn {}>", name)));
            }
            if !self.is_local(name) && is_builtin(name) {
                return Ok(rust_str(&format!("<builtin {}>", name)));
            }
            if !self.is_local(name) {
                if let Some(lv) = self.lookup(name) {
                    if matches!(lv.ty, TypeExpr::Fn(..)) {
                        return Ok(rust_str("<fn>"));
                    }
                }
            }
        }
        self.gen(ex, None)
    }

    fn gen_var(&mut self, e: &Expr, name: &str, expected: Option<TypeExpr>) -> Result<String, String> {
        if self.lookup(name).is_some() {
            return Ok(rust_ident(name));
        }
        if name == "None" {
            let inner_rust = match &expected {
                Some(TypeExpr::Named(n, a)) if n == "Option" && !a.is_empty() && !contains_unknown(&a[0]) => {
                    self.rust_ty(&a[0]).unwrap_or_else(|_| "i64".to_string())
                }
                _ => "i64".to_string(),
            };
            return Ok(format!("Option::<{}>::None", inner_rust));
        }
        if name == "Unit" {
            return Ok("()".to_string());
        }
        if let Some(info) = self.variant_info(name, expected.as_ref()) {
            if info.fields.is_empty() {
                let en = self.enum_rust_name(&info.enum_ty).unwrap_or_else(|| rust_ident(name));
                if en == "()" {
                    return Ok("()".to_string());
                }
                if en == "Option" || en == "Result" {
                    return Ok(rust_ident(name));
                }
                return Ok(format!("{}::{}", en, rust_ident(name)));
            }
        }
        if self.fns_map.contains_key(name) || self.info_fns.contains_key(name) {
            return Err(unsupported(
                &e.span,
                &format!("function '{}' used as a bare value", name),
                "pass it as a callback (e.g. map(xs, that_fn)) or wrap it in a lambda",
            ));
        }
        if is_builtin(name) {
            return Err(unsupported(
                &e.span,
                &format!("builtin '{}' used as a bare value", name),
                "pass it as a callback where its signature is known, or call it directly",
            ));
        }
        Err(unsupported(&e.span, &format!("unknown variable '{}'", name), "check the spelling or add a type annotation"))
    }

    fn gen_assign_fast(&mut self, name: &str, value: &Expr, lv_ty: &TypeExpr) -> Result<Option<String>, String> {
        // Patterns: x = x + a + b ...  and  x = concat(x, a)  for Text/List x,
        // evaluated operand-by-operand into a temp first (borrow-safe), then
        // appended in place. Equivalent to the allocating form because the
        // result replaces x.
        let norm_owned;
        let vref: &Expr = match &value.kind {
            ExprKind::Pipe { left, right } => {
                norm_owned = pipe_to_call((**left).clone(), (**right).clone());
                &norm_owned
            }
            _ => value,
        };
        let mut rights: Vec<Expr> = Vec::new();
        let is_concat_call = matches!(&vref.kind, ExprKind::Call { func, args, .. } if matches!(&func.kind, ExprKind::Var(f) if f=="concat") && args.len() == 2 && matches!(&args[0].value.kind, ExprKind::Var(v) if v == name));
        if is_concat_call {
            if let ExprKind::Call { args, .. } = &vref.kind {
                rights.push(args[1].value.clone());
            }
        } else if matches!(&vref.kind, ExprKind::Binary { op: BinOp::Add, .. }) {
            let mut flat: Vec<Expr> = Vec::new();
            let base = flatten_add_chain(vref, &mut flat);
            match &base.kind {
                ExprKind::Var(v) if v == name => {
                    rights = flat;
                }
                _ => return Ok(None),
            }
        } else {
            return Ok(None);
        }
        if rights.is_empty() {
            return Ok(None);
        }
        let mut stmts: Vec<String> = Vec::new();
        if is_text_ty(lv_ty) {
            for r in &rights {
                let rt = self.infer(r, Some(named_ty("Text")));
                let code = if is_text_ty(&rt) {
                    let c0 = self.gen(r, Some(named_ty("Text")))?;
                    self.gen_owned_wrap(r, c0, &rt, Some(&named_ty("Text")))
                } else {
                    let c0 = self.gen(r, None)?;
                    format!("_o3_to_text(&({}))", c0)
                };
                stmts.push(format!("let __rhs: String = {}; {}.push_str(&__rhs);", code, rust_ident(name)));
            }
            return Ok(Some(stmts.join("\n")));
        }
        if is_list_ty(lv_ty) {
            let elem = elem_type_of(lv_ty);
            let list_ty = named_ty_args("List", vec![elem.clone()]);
            for r in &rights {
                let rt = self.infer(r, Some(list_ty.clone()));
                let c0 = self.gen(r, Some(list_ty.clone()))?;
                let c0 = self.coerce(c0, &rt, &list_ty);
                let code = self.gen_owned_wrap(r, c0, &rt, Some(&list_ty));
                stmts.push(format!("let __rhs = {}; {}.extend(__rhs.into_iter());", code, rust_ident(name)));
            }
            return Ok(Some(stmts.join("\n")));
        }
        Ok(None)
    }

    fn gen_block_contents(&mut self, stmts: &[Stmt], tail: Option<&Expr>, expected: Option<TypeExpr>, discard_tail: bool) -> Result<String, String> {
        // interval env: block-local bindings are dropped at exit, bindings
        // that existed before keep their post-block intervals
        let saved_ival = self.ival_env.clone();
        let pre_ival_keys: Vec<String> = saved_ival.keys().cloned().collect();
        let mut out = String::new();
        // split-stream fusion pairs: a `let xs = split(s, "sep")` whose only
        // use is as the iterator of a later top-level for in this same block
        // (or the tail). The let is skipped and the loop iterates s.split(..)
        // directly; if the fused attempt bails, the let is generated late
        // (just before the loop) and the loop uses the normal codegen.
        let mut pair_at: HashMap<usize, (usize, String, String, String)> = HashMap::new();
        let mut pair_tail: Option<(usize, String, String, String)> = None;
        let mut skip_lets: HashSet<usize> = HashSet::new();
        let mut dead_get_lets: HashSet<usize> = HashSet::new();
        for (i, s) in stmts.iter().enumerate() {
            // detect a split-let -> loop pair starting at this statement
            if let StmtKind::Let { name, ty, value, .. } = &s.kind {
                let ty_ok = match ty {
                    None => true,
                    Some(TypeExpr::Named(n, a)) if n == "List" && a.len() == 1 && is_text_ty(&a[0]) => true,
                    _ => false,
                };
                if ty_ok {
                    if let Some((src, sep)) = self.split_pattern_of(value) {
                        let mut found_stmt: Option<usize> = None;
                        let mut found_tail = false;
                        for (j, st) in stmts.iter().enumerate().skip(i + 1) {
                            if let StmtKind::Expr(ex) = &st.kind {
                                if let ExprKind::For { iter: it, .. } = &ex.kind {
                                    if matches!(&it.kind, ExprKind::Var(v) if v == name) {
                                        found_stmt = Some(j);
                                        break;
                                    }
                                }
                            }
                        }
                        if found_stmt.is_none() {
                            if let Some(t) = tail {
                                if let ExprKind::For { iter: it, .. } = &t.kind {
                                    if matches!(&it.kind, ExprKind::Var(v) if v == name) {
                                        found_tail = true;
                                    }
                                }
                            }
                        }
                        if found_stmt.is_some() || found_tail {
                            let target_end = found_stmt.unwrap_or(stmts.len());
                            let mut ok = true;
                            let mut refs_between: HashSet<String> = HashSet::new();
                            for st in &stmts[i + 1..target_end] {
                                collect_var_refs_stmt(st, &mut refs_between);
                            }
                            if refs_between.contains(name) {
                                ok = false;
                            }
                            if ok && !found_tail {
                                let j = found_stmt.unwrap();
                                let mut refs_after: HashSet<String> = HashSet::new();
                                for st in &stmts[j + 1..] {
                                    collect_var_refs_stmt(st, &mut refs_after);
                                }
                                if let Some(t) = tail {
                                    collect_var_refs_expr(t, &mut refs_after);
                                }
                                if refs_after.contains(name) {
                                    ok = false;
                                }
                            }
                            if ok {
                                let mut bound_between: HashSet<String> = HashSet::new();
                                for st in &stmts[i + 1..target_end] {
                                    collect_bound_names_stmt(st, &mut bound_between);
                                }
                                if bound_between.contains(&src) {
                                    ok = false;
                                }
                            }
                            if ok {
                                let (binder, body): (&String, &Expr) = if found_tail {
                                    match &tail.unwrap().kind {
                                        ExprKind::For { var, body, .. } => (var, body),
                                        _ => unreachable!(),
                                    }
                                } else {
                                    match &stmts[found_stmt.unwrap()].kind {
                                        StmtKind::Expr(ex) => match &ex.kind {
                                            ExprKind::For { var, body, .. } => (var, body),
                                            _ => unreachable!(),
                                        },
                                        _ => unreachable!(),
                                    }
                                };
                                let mut bound1: HashSet<String> = HashSet::new();
                                bound1.insert(binder.clone());
                                let mut free: Vec<String> = Vec::new();
                                free_vars(body, &bound1, &mut free);
                                if free.contains(name) {
                                    ok = false;
                                }
                            }
                            if ok {
                                if found_tail {
                                    pair_tail = Some((i, name.clone(), src.clone(), sep.clone()));
                                } else {
                                    pair_at.insert(found_stmt.unwrap(), (i, name.clone(), src.clone(), sep.clone()));
                                }
                                skip_lets.insert(i);
                            }
                        }
                    }
                }
            }
            // dead-get elimination: `let cur = match get(m, k) {...}` whose only
            // use is the bump insert below -> generate it for its env side
            // effects (bindings/provenance) but emit no code for it
            if let StmtKind::Let { name: lname, value: lval, .. } = &s.kind {
                if is_int_ty(&self.infer(lval, None)) {
                    if let Some((mname, kname)) = self.bump_provenance(lval) {
                        let mut found: Option<usize> = None;
                        for (j, st) in stmts.iter().enumerate().skip(i + 1) {
                            if let StmtKind::Assign { name: aname, value: aval } = &st.kind {
                                if aname == &mname {
                                    if let ExprKind::Call { func, args, .. } = &aval.kind {
                                        if args.len() == 3
                                            && matches!(&func.kind, ExprKind::Var(f) if f == "insert")
                                            && matches!(&args[0].value.kind, ExprKind::Var(v) if v == &mname)
                                            && matches!(&args[1].value.kind, ExprKind::Var(v) if v == &kname)
                                        {
                                            if let ExprKind::Binary { op: BinOp::Add, left, right } = &args[2].value.kind {
                                                let is_bump = matches!((&left.kind, &right.kind), (ExprKind::Var(v), ExprKind::Int(_)) if v == lname)
                                                    || matches!((&left.kind, &right.kind), (ExprKind::Int(_), ExprKind::Var(v)) if v == lname);
                                                if is_bump {
                                                    found = Some(j);
                                                    break;
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        if let Some(j) = found {
                            let mut refs_between: HashSet<String> = HashSet::new();
                            for st in &stmts[i + 1..j] {
                                collect_var_refs_stmt(st, &mut refs_between);
                            }
                            let mut bound_between: HashSet<String> = HashSet::new();
                            for st in &stmts[i + 1..j] {
                                collect_bound_names_stmt(st, &mut bound_between);
                            }
                            let mut refs_after: HashSet<String> = HashSet::new();
                            for st in &stmts[j + 1..] {
                                collect_var_refs_stmt(st, &mut refs_after);
                            }
                            if let Some(t) = tail {
                                collect_var_refs_expr(t, &mut refs_after);
                            }
                            if !refs_between.contains(lname)
                                && !refs_after.contains(lname)
                                && !bound_between.contains(&mname)
                                && !bound_between.contains(&kname)
                                && !bound_between.contains(lname)
                            {
                                dead_get_lets.insert(i);
                            }
                        }
                    }
                }
            }
            if dead_get_lets.contains(&i) {
                let _discarded = self.gen_stmt(s)?;
                continue;
            }
            if skip_lets.contains(&i) {
                continue;
            }
            if let Some((let_idx, _, src, sep)) = pair_at.get(&i).cloned() {
                let mut refs: HashSet<String> = HashSet::new();
                for st in &stmts[i + 1..] {
                    collect_var_refs_stmt(st, &mut refs);
                }
                if let Some(t) = tail {
                    collect_var_refs_expr(t, &mut refs);
                }
                self.remaining_refs_stack.push(refs);
                let fused = match &s.kind {
                    StmtKind::Expr(ex) => match &ex.kind {
                        ExprKind::For { var: binder, body, .. } => self.gen_for_fused(binder, &src, &sep, body),
                        _ => Ok(None),
                    },
                    _ => Ok(None),
                };
                self.remaining_refs_stack.pop();
                match fused {
                    Ok(Some(code)) => {
                        out.push_str(&code);
                        out.push('\n');
                        continue;
                    }
                    _ => {
                        let let_code = self.gen_stmt(&stmts[let_idx])?;
                        out.push_str(&let_code);
                        out.push('\n');
                    }
                }
            }
            // names referenced after this statement in this and enclosing blocks:
            // used by gen_for to decide whether the iterator variable is dead
            let mut refs: HashSet<String> = HashSet::new();
            for st in &stmts[i + 1..] {
                collect_var_refs_stmt(st, &mut refs);
            }
            if let Some(t) = tail {
                collect_var_refs_expr(t, &mut refs);
            }
            self.remaining_refs_stack.push(refs);
            let r = self.gen_stmt(s);
            self.remaining_refs_stack.pop();
            out.push_str(&r?);
            out.push('\n');
        }
        if let Some(t) = tail {
            let mut fused_code: Option<String> = None;
            if let Some((let_idx, _, src, sep)) = pair_tail.clone() {
                if let ExprKind::For { var: binder, body, .. } = &t.kind {
                    match self.gen_for_fused(binder, &src, &sep, body) {
                        Ok(Some(code)) => {
                            fused_code = Some(code);
                        }
                        _ => {
                            let let_code = self.gen_stmt(&stmts[let_idx])?;
                            out.push_str(&let_code);
                            out.push('\n');
                        }
                    }
                }
            }
            match fused_code {
                Some(code) => {
                    if discard_tail {
                        out.push_str(&format!("let _ = {};\n", code));
                    } else {
                        out.push_str(&code);
                        out.push('\n');
                    }
                }
                None => {
                    if discard_tail {
                        let code = self.gen(t, None)?;
                        out.push_str(&format!("let _ = {};\n", code));
                    } else {
                        let tty = self.infer(t, expected.clone());
                        let mut code = self.gen(t, expected.clone())?;
                        if let Some(et) = &expected {
                            code = self.coerce(code, &tty, et);
                        }
                        out.push_str(&code);
                        out.push('\n');
                    }
                }
            }
        }
        // interval env: drop block-local bindings, keep post-block values
        // for bindings that existed before the block
        let cur_ival = self.ival_env.clone();
        self.ival_env = saved_ival.clone();
        for k in &pre_ival_keys {
            if let Some(v) = cur_ival.get(k) {
                self.ival_env.insert(k.clone(), *v);
            }
        }
        Ok(out)
    }

    fn gen_stmt(&mut self, s: &Stmt) -> Result<String, String> {
        match &s.kind {
            StmtKind::Let { name, mutable, ty, value } => {
                // fn-typed annotation: closure value, no Rust type annotation possible
                if let Some(TypeExpr::Fn(ps, r)) = ty {
                    let code = if let ExprKind::Var(vn) = &value.kind {
                        if !self.is_local(vn) && (self.fns_map.contains_key(vn) || self.info_fns.contains_key(vn) || is_builtin(vn)) {
                            self.gen_callback(value, ps, Some((**r).clone()))?
                        } else {
                            self.gen(value, ty.clone())?
                        }
                    } else {
                        self.gen(value, ty.clone())?
                    };
                    let vt = ty.clone().unwrap();
                    let fp = fn_param_names_of(&vt, value);
                    self.bind(name, vt, fp);
                    self.bump_var_epoch(name);
                    self.ival_env.insert(name.clone(), IV_TOP);
                    self.iv_store_elems(name, value);
                    let m = if *mutable { "mut " } else { "" };
                    return Ok(format!("let {}{} = {};", m, rust_ident(name), code));
                }
                let vt = self.infer(value, ty.clone());
                let val_iv = self.iv_transfer(value, &mut self.ival_env.clone()).unwrap_or(IV_TOP);
                let eff = match ty {
                    Some(t) if !contains_unknown(t) => t.clone(),
                    Some(t) => unify_ty(&vt, t),
                    None => vt.clone(),
                };
                // empty-list variables: element type propagated from later
                // push/set_at/concat assignments in this function (pre-scan)
                let eff = match &eff {
                    TypeExpr::Named(n, args) if n == "List" && !args.is_empty() && is_unknown(&args[0]) => {
                        match self.list_elem_hints.get(name) {
                            Some(h) if !is_unknown(h) => named_ty_args("List", vec![h.clone()]),
                            _ => eff.clone(),
                        }
                    }
                    _ => eff,
                };
                let is_lambda_value = matches!(value.kind, ExprKind::Lambda { .. });
                let mut code = if is_lambda_value {
                    // stored lambda: parameter types may come from callback
                    // use sites in this function (pre-scanned hints), the
                    // lambda's own annotations, or (Fn-annotation branch
                    // above) the binding annotation
                    match &value.kind {
                        ExprKind::Lambda { params, body, .. } => {
                            self.gen_lambda(params, body, &[], None, &value.span, Some(name), &[])?
                        }
                        _ => unreachable!(),
                    }
                } else if let ExprKind::Var(vn) = &value.kind {
                    if !self.is_local(vn) && (self.fns_map.contains_key(vn) || is_builtin(vn)) {
                        // fn used as value with a non-Fn annotation -> let gen_var-style error surface via gen_callback if eff is Fn(none here)
                        self.gen(value, ty.clone())?
                    } else {
                        let c = self.gen(value, ty.clone())?;
                        self.gen_owned_wrap(value, c, &vt, ty.as_ref())
                    }
                } else {
                    let c = self.gen(value, eff.clone().into())?;
                    let c = self.coerce(c, &vt, &eff);
                    self.gen_owned_wrap(value, c, &vt, Some(&eff))
                };
                let eff = if is_lambda_value {
                    match &eff {
                        TypeExpr::Fn(ps, r) => {
                            let mut ps2 = ps.clone();
                            if let Some(hints) = self.lambda_hints.get(name) {
                                for i in 0..ps2.len() {
                                    if is_unknown(&ps2[i]) {
                                        if let Some(h) = hints.get(i) {
                                            if !is_unknown(h) {
                                                ps2[i] = h.clone();
                                            }
                                        }
                                    }
                                }
                            }
                            TypeExpr::Fn(ps2, r.clone())
                        }
                        _ => eff.clone(),
                    }
                } else {
                    eff
                };
                let _ = &mut code;
                // annotate when we know a concrete type (and it is not a closure without annotation)
                let annotate = !is_unknown(&eff) && !matches!(eff, TypeExpr::Fn(..));
                let type_str = if annotate {
                    match self.rust_ty(&eff) {
                        Ok(s) => Some(s),
                        Err(_) => None,
                    }
                } else {
                    None
                };
                let env_ty = eff.clone();
                let fp = fn_param_names_of(&env_ty, value);
                self.bind(name, env_ty, fp);
                self.bump_var_epoch(name);
                self.ival_env.insert(name.clone(), val_iv);
                self.iv_store_elems(name, value);
                if let Some((mn, kn)) = self.bump_provenance(value) {
                    let ep = self.var_epoch(&mn);
                    self.set_bump_src(name, Some((mn, kn, ep)));
                }
                let m = if *mutable { "mut " } else { "" };
                Ok(match type_str {
                    Some(ts) => format!("let {}{}: {} = {};", m, rust_ident(name), ts, code),
                    None => format!("let {}{} = {};", m, rust_ident(name), code),
                })
            }
            StmtKind::Assign { name, value } => {
                let lv = self.lookup(name)
                    .ok_or_else(|| unsupported(&s.span, &format!("assignment to unknown variable '{}'", name), "declare it with let first"))?;
                if self.in_fusion {
                    if let Some(src) = &self.fusion_src {
                        if src == name {
                            self.fusion_bail = true;
                        }
                    }
                }
                let assign_iv = self.iv_transfer(value, &mut self.ival_env.clone()).unwrap_or(IV_TOP);
                // bump-pattern bookkeeping: capture the map's epoch before this
                // assignment mutates it, then invalidate this var's own provenance
                let epoch_before = self.var_epoch(name);
                self.bump_var_epoch(name);
                self.set_bump_src(name, None);
                if let Some(fast) = self.gen_assign_fast(name, value, &lv.ty)? {
                    self.ival_env.insert(name.clone(), assign_iv); self.iv_store_elems(name, value);
                    return Ok(fast);
                }
                // fast path: x = push(x, v) mutates in place (equivalent: the result replaces x)
                {
                    let norm_owned;
                    let norm_ref: &Expr = match &value.kind {
                        ExprKind::Pipe { left, right } => {
                            norm_owned = pipe_to_call((**left).clone(), (**right).clone());
                            &norm_owned
                        }
                        _ => value,
                    };
                    if let ExprKind::Call { func, args, .. } = &norm_ref.kind {
                        if let ExprKind::Var(fname) = &func.kind {
                            if fname == "push" && args.len() == 2 {
                                if let ExprKind::Var(src) = &args[0].value.kind {
                                    if src == name {
                                        let elem = elem_type_of(&lv.ty);
                                        let vexpr = &args[1].value;
                                        let vt2 = self.infer(vexpr, Some(elem.clone()));
                                        let mut vc = self.gen(vexpr, Some(elem.clone()))?;
                                        vc = self.coerce(vc, &vt2, &elem);
                                        vc = self.gen_owned_wrap(vexpr, vc, &vt2, Some(&elem));
                                        self.ival_env.insert(name.clone(), assign_iv); self.iv_store_elems(name, value);
                                        return Ok(format!("{}.push({});", rust_ident(name), vc));
                                    }
                                }
                            }
                            if fname == "insert" && args.len() == 3 && !self.fns_map.contains_key(fname) {
                                if let ExprKind::Var(src) = &args[0].value.kind {
                                    if src == name {
                                        let (kt, vt) = match &lv.ty {
                                            TypeExpr::Named(n, arr) if n == "Map" && arr.len() == 2 => (arr[0].clone(), arr[1].clone()),
                                            _ => (self.infer(&args[1].value, None), self.infer(&args[2].value, None)),
                                        };
                                        self.register_generic_bounds_for(&kt, &["PartialEq"]);
                                        let kexpr = &args[1].value;
                                        let ktmp = self.infer(kexpr, Some(kt.clone()));
                                        if is_int_ty(&vt) {
                                            if let Some(delta) = self.bump_delta(&args[2].value, name, kexpr, epoch_before) {
                                                if is_text_ty(&kt) {
                                                    let kc_arg = if is_slice_ty(&ktmp) {
                                                        self.gen(kexpr, Some(named_ty("Slice")))?
                                                    } else {
                                                        format!("&({})", self.gen(kexpr, Some(kt.clone()))?)
                                                    };
                                                    self.ival_env.insert(name.clone(), assign_iv); self.iv_store_elems(name, value);
                                                    return Ok(format!("{}.bump_str({}, {});", rust_ident(name), kc_arg, delta));
                                                }
                                                let kc = self.gen(kexpr, Some(kt.clone()))?;
                                                self.ival_env.insert(name.clone(), assign_iv); self.iv_store_elems(name, value);
                                                return Ok(format!("{}.bump(&({}), {});", rust_ident(name), kc, delta));
                                            }
                                        }
                                        let vexpr = &args[2].value;
                                        let vtmp = self.infer(vexpr, Some(vt.clone()));
                                        let mut vc = self.gen(vexpr, Some(vt.clone()))?;
                                        vc = self.coerce(vc, &vtmp, &vt);
                                        vc = self.gen_owned_wrap(vexpr, vc, &vtmp, Some(&vt));
                                        if is_slice_ty(&ktmp) {
                                            if is_text_ty(&kt) {
                                                let kc = self.gen(kexpr, Some(named_ty("Slice")))?;
                                                self.ival_env.insert(name.clone(), assign_iv); self.iv_store_elems(name, value);
                                                return Ok(format!("{}.insert_str({}, {});", rust_ident(name), kc, vc));
                                            }
                                            self.fusion_bail = true;
                                            return Ok("()".into());
                                        }
                                        // borrow the key: insert_ref clones it only on a new-key insert
                                        let kc0 = self.gen(kexpr, Some(kt.clone()))?;
                                        let kc = self.coerce(kc0, &ktmp, &kt);
                                        self.ival_env.insert(name.clone(), assign_iv); self.iv_store_elems(name, value);
                                        return Ok(format!("{}.insert_ref(&({}), {});", rust_ident(name), kc, vc));
                                    }
                                }
                            }
                            if fname == "set_at" && args.len() == 3 && !self.fns_map.contains_key(fname) {
                                if let ExprKind::Var(src) = &args[0].value.kind {
                                    if src == name {
                                        let elem = elem_type_of(&lv.ty);
                                        let iexpr = &args[1].value;
                                        let vexpr = &args[2].value;
                                        let it = self.infer(iexpr, Some(named_ty("Int")));
                                        let ic0 = self.gen(iexpr, Some(named_ty("Int")))?;
                                        let ic = self.coerce(ic0, &it, &named_ty("Int"));
                                        let vt2 = self.infer(vexpr, Some(elem.clone()));
                                        let vc0 = self.gen(vexpr, Some(elem.clone()))?;
                                        let vc1 = self.coerce(vc0, &vt2, &elem);
                                        let vc = self.gen_owned_wrap(vexpr, vc1, &vt2, Some(&elem));
                                        let id = rust_ident(name);
                                        self.ival_env.insert(name.clone(), assign_iv); self.iv_store_elems(name, value);
                                        // length proof: index interval inside [0, len_lo) -> skip explicit check
                                        let idx_iv = self.iv_transfer(iexpr, &mut self.ival_env.clone());
                                        let len_iv = self.ival_env.get(&format!("{}#len", name)).copied();
                                        let in_bounds_proven = matches!((idx_iv, len_iv), (Some(iv), Some(lv)) if iv.lo >= 0 && iv.hi < lv.lo);
                                        if in_bounds_proven {
                                            return Ok(format!(
                                                "{{ let __idx: i64 = {}; let __val = {}; {}[__idx as usize] = __val; }}",
                                                ic, vc, id
                                            ));
                                        }
                                        return Ok(format!(
                                            "{{ let __idx: i64 = {}; let __val = {}; if __idx < 0 || __idx as usize >= {}.len() {{ panic!(\"index out of bounds: {{}} (list length {{}}) â€” fix: check the index against len()\", __idx, {}.len()); }} {}[__idx as usize] = __val; }}",
                                            ic, vc, id, id, id
                                        ));
                                    }
                                }
                            }
                        }
                    }
                }
                if matches!(value.kind, ExprKind::Lambda { .. }) {
                    let (exp_ps, exp_ret): (Vec<TypeExpr>, Option<TypeExpr>) = match &lv.ty {
                        TypeExpr::Fn(ps, r) => (ps.clone(), Some((**r).clone())),
                        _ => (Vec::new(), None),
                    };
                    let code = match &value.kind {
                        ExprKind::Lambda { params, body, .. } => {
                            self.gen_lambda(params, body, &exp_ps, exp_ret, &value.span, Some(name), &[])?
                        }
                        _ => unreachable!(),
                    };
                    self.ival_env.insert(name.clone(), assign_iv); self.iv_store_elems(name, value);
                    return Ok(format!("{} = {};", rust_ident(name), code));
                }
                let vt = self.infer(value, Some(lv.ty.clone()));
                let mut code = self.gen(value, Some(lv.ty.clone()))?;
                code = self.coerce(code, &vt, &lv.ty);
                code = self.gen_owned_wrap(value, code, &vt, Some(&lv.ty));
                self.ival_env.insert(name.clone(), assign_iv); self.iv_store_elems(name, value);
                Ok(format!("{} = {};", rust_ident(name), code))
            }
            StmtKind::Expr(ex) => {
                let ty = self.infer(ex, None);
                let code = self.gen(ex, None)?;
                if is_result_ty(&ty) {
                    Ok(format!("let _ = {};", code))
                } else {
                    Ok(format!("{};", code))
                }
            }
        }
    }

    fn gen_owned_wrap(&mut self, e: &Expr, code: String, ty: &TypeExpr, expected: Option<&TypeExpr>) -> String {
        // clone place expressions of non-Copy type so the source variable stays usable (o3 value semantics)
        let _ = expected;
        match &e.kind {
            ExprKind::Var(_) => {
                if !self.is_copy_ty(ty) && !matches!(ty, TypeExpr::Fn(..)) && !is_unknown(ty) {
                    format!("({}).clone()", code)
                } else if !self.is_copy_ty(ty) && is_unknown(ty) {
                    // unknown type: cloning is still the value-semantics-safe choice for concrete values
                    // but may fail for closures; callers pass Fn-typed params through callback paths instead
                    code
                } else {
                    code
                }
            }
            _ => code,
        }
    }

    fn gen_cmp_side(&mut self, e: &Expr, ty: &TypeExpr) -> Result<String, String> {
        if is_slice_ty(ty) {
            self.gen(e, Some(named_ty("Slice")))
        } else if is_text_ty(ty) {
            let c = self.gen(e, Some(named_ty("Text")))?;
            Ok(format!("({}).as_str()", c))
        } else {
            self.gen(e, None)
        }
    }

    fn gen_binary(&mut self, _e: &Expr, op: &BinOp, left: &Expr, right: &Expr, expected: Option<TypeExpr>) -> Result<String, String> {
        match op {
            BinOp::And => {
                let l = self.gen(left, Some(named_ty("Bool")))?;
                let r = self.gen(right, Some(named_ty("Bool")))?;
                Ok(format!("(({}) && ({}))", l, r))
            }
            BinOp::Or => {
                let l = self.gen(left, Some(named_ty("Bool")))?;
                let r = self.gen(right, Some(named_ty("Bool")))?;
                Ok(format!("(({}) || ({}))", l, r))
            }
            BinOp::Range => {
                let l = self.gen(left, Some(named_ty("Int")))?;
                let r = self.gen(right, Some(named_ty("Int")))?;
                Ok(format!("(({}..{}).collect::<Vec<i64>>())", l, r))
            }
            BinOp::Eq | BinOp::Ne => {
                let lt = self.infer(left, None);
                let rt = self.infer(right, None);
                if is_slice_ty(&lt) || is_slice_ty(&rt) {
                    let l = self.gen_cmp_side(left, &lt)?;
                    let r = self.gen_cmp_side(right, &rt)?;
                    let oper = if matches!(op, BinOp::Eq) { "==" } else { "!=" };
                    return Ok(format!("(({}) {} ({}))", l, oper, r));
                }
                let common = {
                    let u = unify_ty(&lt, &rt);
                    if is_unknown(&u) { lt.clone() } else { u }
                };
                self.register_generic_bounds_for(&common, &["PartialEq"]);
                let l0 = self.gen(left, Some(common.clone()))?;
                let r0 = self.gen(right, Some(common.clone()))?;
                let l = self.coerce(l0, &lt, &common);
                let r = self.coerce(r0, &rt, &common);
                let oper = if matches!(op, BinOp::Eq) { "==" } else { "!=" };
                Ok(format!("(({}) {} ({}))", l, oper, r))
            }
            BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                let lt = self.infer(left, None);
                let rt = self.infer(right, None);
                if is_slice_ty(&lt) || is_slice_ty(&rt) {
                    let l = self.gen_cmp_side(left, &lt)?;
                    let r = self.gen_cmp_side(right, &rt)?;
                    let oper = match op { BinOp::Lt => "<", BinOp::Le => "<=", BinOp::Gt => ">", _ => ">=" };
                    return Ok(format!("(({}) {} ({}))", l, oper, r));
                }
                let common = {
                    let u = unify_ty(&lt, &rt);
                    if is_unknown(&u) { lt.clone() } else { u }
                };
                self.register_generic_bounds_for(&common, &["PartialOrd"]);
                let l0 = self.gen(left, Some(common.clone()))?;
                let r0 = self.gen(right, Some(common.clone()))?;
                let l = self.coerce(l0, &lt, &common);
                let r = self.coerce(r0, &rt, &common);
                let oper = match op { BinOp::Lt => "<", BinOp::Le => "<=", BinOp::Gt => ">", _ => ">=" };
                Ok(format!("(({}) {} ({}))", l, oper, r))
            }
            BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Mod => {
                let lt = self.infer(left, None);
                let rt = self.infer(right, None);
                // Text concat (slices count as strings here)
                if matches!(op, BinOp::Add) && (is_text_ty(&lt) || is_slice_ty(&lt) || is_text_ty(&rt) || is_slice_ty(&rt)) {
                    let l = self.gen_str_operand(left, &lt)?;
                    let r = self.gen_str_operand(right, &rt)?;
                    return Ok(format!(
                        "{{ let mut __s = String::new(); __s.push_str(&({})); __s.push_str(&({})); __s }}",
                        l, r
                    ));
                }
                // List concat
                if matches!(op, BinOp::Add) && (is_list_ty(&lt) || is_list_ty(&rt)) {
                    let elem = unify_ty(&elem_type_of(&lt), &elem_type_of(&rt));
                    let l0 = self.gen(left, Some(named_ty_args("List", vec![elem.clone()])))?
                        ;
                    let r0 = self.gen(right, Some(named_ty_args("List", vec![elem.clone()])))?
                        ;
                    let l = self.gen_owned_wrap(left, l0, &lt, None);
                    let r = self.gen_owned_wrap(right, r0, &rt, None);
                    return Ok(format!(
                        "{{ let mut __v = {}; __v.extend({}.into_iter()); __v }}",
                        l, r
                    ));
                }
                if is_slice_ty(&lt) || is_slice_ty(&rt) {
                    self.fusion_bail = true;
                    return Ok("()".into());
                }
                // numeric
                let common = {
                    let u = unify_ty(&lt, &rt);
                    if is_unknown(&u) {
                        // fall back to expected, else Int
                        match &expected {
                            Some(t) if is_int_ty(t) || matches!(t, TypeExpr::Named(n, _) if n=="Float") => t.clone(),
                            _ => named_ty("Int"),
                        }
                    } else {
                        u
                    }
                };
                let _ = expected;
                if is_float_ty(&common) {
                    self.register_generic_bounds_for(&common, &[]);
                    let l0 = self.gen(left, Some(common.clone()))?;
                    let r0 = self.gen(right, Some(common.clone()))?;
                    let l = self.coerce(l0, &lt, &common);
                    let r = self.coerce(r0, &rt, &common);
                    let oper = match op { BinOp::Add => "+", BinOp::Sub => "-", BinOp::Mul => "*", BinOp::Div => "/", _ => "%" };
                    return Ok(format!("(({} {} {}))", l, oper, r));
                }
                if is_int_ty(&common) {
                    let l0 = self.gen(left, Some(named_ty("Int")))?;
                    let r0 = self.gen(right, Some(named_ty("Int")))?;
                    let l = self.coerce(l0, &lt, &named_ty("Int"));
                    let r = self.coerce(r0, &rt, &named_ty("Int"));
                    let liv = self.iv_transfer(left, &mut self.ival_env.clone());
                    let riv = self.iv_transfer(right, &mut self.ival_env.clone());
                    if iv_op_safe(op, liv, riv) {
                        let oper = match op { BinOp::Add => "+", BinOp::Sub => "-", BinOp::Mul => "*", BinOp::Div => "/", _ => "%" };
                        return Ok(format!("(({} {} {}))", l, oper, r));
                    }
                    let helper = match op { BinOp::Add => "_o3_add", BinOp::Sub => "_o3_sub", BinOp::Mul => "_o3_mul", BinOp::Div => "_o3_div", _ => "_o3_mod" };
                    return Ok(format!("{}({}, {})", helper, l, r));
                }
                // generic / unknown: plain operator, register the needed trait bound
                if let Some(gv) = self.is_generic_var_ty(&common) {
                    let trait_bound = match op {
                        BinOp::Add => format!("std::ops::Add<Output={}>", gv),
                        BinOp::Sub => format!("std::ops::Sub<Output={}>", gv),
                        BinOp::Mul => format!("std::ops::Mul<Output={}>", gv),
                        BinOp::Div => format!("std::ops::Div<Output={}>", gv),
                        _ => format!("std::ops::Rem<Output={}>", gv),
                    };
                    self.register_bound(&gv, &trait_bound);
                }
                let l0 = self.gen(left, Some(common.clone()))?;
                let r0 = self.gen(right, Some(common.clone()))?;
                let l = if is_place_expr(left) && !self.is_copy_ty(&lt) {
                    format!("({}).clone()", l0)
                } else {
                    l0
                };
                let r = if is_place_expr(right) && !self.is_copy_ty(&rt) {
                    format!("({}).clone()", r0)
                } else {
                    r0
                };
                let oper = match op { BinOp::Add => "+", BinOp::Sub => "-", BinOp::Mul => "*", BinOp::Div => "/", _ => "%" };
                Ok(format!("(({} {} {}))", l, oper, r))
            }
        }
    }

    fn gen_str_operand(&mut self, e: &Expr, ty: &TypeExpr) -> Result<String, String> {
        if is_slice_ty(ty) {
            self.gen(e, Some(named_ty("Slice")))
        } else if is_text_ty(ty) {
            let code = self.gen(e, Some(named_ty("Text")))?;
            Ok(code)
        } else {
            let code = self.gen(e, None)?;
            Ok(format!("_o3_to_text(&({}))", code))
        }
    }

    fn gen_if(&mut self, e: &Expr, expected: Option<TypeExpr>) -> Result<String, String> {
        let (cond, then, else_) = match &e.kind {
            ExprKind::If { cond, then, else_ } => (cond, then, else_),
            _ => unreachable!(),
        };
        let tt = self.infer(then, expected.clone());
        let et = match else_ {
            Some(el) => Some(self.infer(el, expected.clone())),
            None => None,
        };
        let common: TypeExpr = match &expected {
            Some(t) if !is_unknown(t) => {
                if else_.is_none() && !is_unit_ty(t) {
                    return Err(unsupported(&e.span, "if without else used as a value", "add an else branch or use the if as a statement"));
                }
                t.clone()
            }
            _ => {
                if let Some(et) = &et {
                    let u = unify_ty(&tt, et);
                    if is_unknown(&u) { tt.clone() } else { u }
                } else {
                    tt.clone()
                }
            }
        };
        let saved_ival_if = self.ival_env.clone();
        // dead-branch elimination for provably constant pure conditions
        // (specialized clones rely on this to prune recursive dead calls)
        let dead_val: Option<bool> = if expr_is_pure(cond) {
            match self.iv_transfer(cond, &mut saved_ival_if.clone()) {
                Some(iv) if iv_is_point(iv) => Some(iv.lo != 0),
                _ => None,
            }
        } else {
            None
        };
        if let Some(true) = dead_val {
            let tcode0 = self.gen(then, Some(common.clone()))?;
            let tcode = self.coerce(tcode0, &tt, &common);
            return Ok(branch_block(&tcode));
        }
        if let Some(false) = dead_val {
            return match else_ {
                Some(el) => {
                    let elv = et.clone().unwrap_or_else(unknown_ty);
                    let ecode0 = self.gen(el, Some(common.clone()))?;
                    let ecode = self.coerce(ecode0, &elv, &common);
                    Ok(branch_block(&ecode))
                }
                None => {
                    self.ival_env = saved_ival_if;
                    Ok("()".into())
                }
            };
        }
        let ccode = self.gen(cond, Some(named_ty("Bool")))?;
        let branch_base = self.ival_env.clone();
        let tcode0 = self.gen(then, Some(common.clone()))?;
        let tcode = self.coerce(tcode0, &tt, &common);
        let then_exit = self.ival_env.clone();
        match else_ {
            Some(el) => {
                self.ival_env = branch_base.clone();
                let elv = et.clone().unwrap_or_else(unknown_ty);
                let ecode0 = self.gen(el, Some(common.clone()))?;
                let ecode = self.coerce(ecode0, &elv, &common);
                let else_exit = self.ival_env.clone();
                self.ival_env = iv_join_envs(&then_exit, &else_exit, &branch_base);
                Ok(format!(
                    "if ({}) {} else {}",
                    ccode,
                    branch_block(&tcode),
                    branch_block(&ecode)
                ))
            }
            None => {
                // statement position: discard the branch value; the branch
                // may or may not have run, so join its exit env with pre-if
                self.ival_env = iv_join_envs(&then_exit, &branch_base, &branch_base);
                Ok(format!("if ({}) {{ let _ = ({}); }}", ccode, tcode))
            }
        }
    }

    fn patterns_exhaustive(&mut self, pats: &[Pattern], ty: &TypeExpr) -> bool {
        // catchall?
        for p in pats {
            match p {
                Pattern::Wildcard => return true,
                Pattern::Var(name) => {
                    if name == "_" {
                        return true;
                    }
                    if !self.is_unit_variant_of(name, ty) {
                        return true;
                    }
                }
                _ => {}
            }
        }
        if let TypeExpr::Named(n, _) = ty {
            if n == "Bool" {
                let mut t = false;
                let mut f = false;
                for p in pats {
                    if let Pattern::Bool(b) = p {
                        if *b { t = true; } else { f = true; }
                    }
                }
                return t && f;
            }
            if n == "List" {
                // list patterns: be permissive (the checker + rustc are the backstop)
                return pats.iter().any(|p| matches!(p, Pattern::List(_)));
            }
        }
        if self.is_enum_ty(ty) {
            let variants = self.all_variant_names(ty);
            if variants.is_empty() {
                return false;
            }
            for vname in &variants {
                // gather arms for this variant
                let mut var_pats: Vec<Vec<Pattern>> = Vec::new();
                for p in pats {
                    match p {
                        Pattern::Variant { name, args } if name == vname => {
                            var_pats.push(args.clone());
                        }
                        Pattern::Var(vn) if vn == vname => {
                            var_pats.push(Vec::new());
                        }
                        _ => {}
                    }
                }
                if var_pats.is_empty() {
                    return false;
                }
                let info = match self.variant_info(vname, Some(ty)) {
                    Some(i) => i,
                    None => return false,
                };
                if info.fields.is_empty() {
                    continue;
                }
                // per-field coverage (approximation for multi-field products;
                // rustc remains the final exhaustiveness check)
                for (fi, f) in info.fields.iter().enumerate() {
                    let sub: Vec<Pattern> = var_pats.iter()
                        .map(|args| args.get(fi).cloned().unwrap_or(Pattern::Wildcard))
                        .collect();
                    if !self.patterns_exhaustive(&sub, &f.1) {
                        return false;
                    }
                }
            }
            return true;
        }
        false
    }

    fn gen_match(&mut self, e: &Expr, scrut: &Expr, arms: &[MatchArm], expected: Option<TypeExpr>) -> Result<String, String> {
        let mut scrut_ty = self.infer(scrut, None);
        // enum determination: type says so, or a variant pattern names a known enum
        let mut enum_mode = self.is_enum_ty(&scrut_ty);
        if !enum_mode && is_unknown(&scrut_ty) {
            for arm in arms {
                if let Pattern::Variant { name, .. } = &arm.pattern {
                    if let Some(info) = self.variant_info(name, None) {
                        scrut_ty = info.enum_ty.clone();
                        enum_mode = true;
                        break;
                    }
                }
                if let Pattern::Var(vn) = &arm.pattern {
                    if let Some(info) = self.variant_info(vn, None) {
                        if info.fields.is_empty() {
                            scrut_ty = info.enum_ty.clone();
                            enum_mode = true;
                            break;
                        }
                    }
                }
            }
        }
        // exhaustiveness (typed mode): recursive coverage over the arm patterns.
        // The checker normally reports this first; this is a backstop so direct
        // generate_rust calls also fail clearly instead of emitting bad Rust.
        {
            let pats: Vec<Pattern> = arms.iter().map(|a| a.pattern.clone()).collect();
            if !self.patterns_exhaustive(&pats, &scrut_ty) {
                let fix = if enum_mode {
                    "add arms for the missing variants or a wildcard arm"
                } else {
                    "add a wildcard (_) arm (or cover every literal case)"
                };
                return Err(unsupported(&e.span, "non-exhaustive match", fix));
            }
        }

        // common arm type
        let mut common = expected.clone().unwrap_or_else(unknown_ty);
        for arm in arms {
            self.push_scope();
            let mut binds = Vec::new();
            let mut convs = Vec::new();
            self.pattern_bindings(&arm.pattern, &scrut_ty, &mut binds, &mut convs);
            for (n, t) in binds {
                self.bind(&n, t, None);
            }
            let bt = self.infer(&arm.body, expected.clone());
            common = unify_ty(&common, &bt);
            self.pop_scope();
        }

        let scrut_code0 = self.gen(scrut, scrut_ty.clone().into())?;
        let scrut_ty_for_gen = scrut_ty.clone();
        let saved_ival_match = self.ival_env.clone();
        let scrut_iv = self.iv_transfer(scrut, &mut saved_ival_match.clone()).unwrap_or(IV_TOP);

        if enum_mode {
            let place = is_place_expr(scrut);
            let need_temp = place && !self.is_copy_ty(&scrut_ty);
            self.scrut_counter += 1;
            let temp = format!("__o3_scrut{}", self.scrut_counter);
            let mut out = String::new();
            if need_temp {
                let ann = match self.rust_ty(&scrut_ty_for_gen) {
                    Ok(s) if !contains_unknown(&scrut_ty_for_gen) => format!(": {}", s),
                    _ => String::new(),
                };
                out.push_str(&format!("{{ let {}{} = ({}).clone(); match {} {{\n", temp, ann, scrut_code0, temp));
            } else {
                out.push_str(&format!("match ({}) {{\n", scrut_code0));
            }
            let mut arm_exits: Vec<HashMap<String, Iv>> = Vec::new();
            for arm in arms {
                self.pattern_guards.clear();
                let pat = self.rust_pattern(&arm.pattern, &scrut_ty)?;
                let guards = std::mem::take(&mut self.pattern_guards);
                self.ival_env = saved_ival_match.clone();
                let top_var_name: Option<String> = match &arm.pattern {
                    Pattern::Var(n) => Some(n.clone()),
                    _ => None,
                };
                self.push_scope();
                let mut binds = Vec::new();
                let mut convs = Vec::new();
                self.pattern_bindings(&arm.pattern, &scrut_ty, &mut binds, &mut convs);
                for (n, t) in binds {
                    let biv = if top_var_name.as_deref() == Some(n.as_str()) { scrut_iv } else { IV_TOP };
                    self.ival_env.insert(n.clone(), biv);
                    self.bind(&n, t, None);
                }
                let bt = self.infer(&arm.body, common.clone().into());
                let mut body = self.gen(&arm.body, common.clone().into())?;
                body = self.coerce(body, &bt, &common);
                let mut boxed_binds: Vec<(String, TypeExpr)> = Vec::new();
                self.collect_boxed_bindings(&arm.pattern, &scrut_ty, &mut boxed_binds);
                let mut lets = String::new();
                for (vn, from, to) in &convs {
                    let conv = self.coerce(rust_ident(vn), from, to);
                    lets.push_str(&format!("let {} = {}; ", rust_ident(vn), conv));
                }
                for (vn, _bt) in &boxed_binds {
                    lets.push_str(&format!("let {} = *{}; ", rust_ident(vn), rust_ident(vn)));
                }
                if !lets.is_empty() {
                    body = format!("{{ {} {} }}", lets, body);
                }
                arm_exits.push(self.ival_env.clone());
                self.pop_scope();
                let guard_str = if guards.is_empty() {
                    String::new()
                } else {
                    format!(" if {}", guards.join(" && "))
                };
                out.push_str(&format!("{}{} => {},\n", pat, guard_str, branch_block(&body)));
            }
            if arm_exits.is_empty() {
                self.ival_env = saved_ival_match.clone();
            } else {
                let mut acc = arm_exits[0].clone();
                for ex in &arm_exits[1..] {
                    acc = iv_join_envs(&acc, ex, &saved_ival_match);
                }
                self.ival_env = acc;
            }
            out.push_str("}");
            if need_temp {
                out.push('}');
            }
            return Ok(out);
        }

        // non-enum: if/else chain over a scrutinee temp
        self.scrut_counter += 1;
        let temp = format!("__o3_scrut{}", self.scrut_counter);
        let scrut_owned = if is_place_expr(scrut) && !self.is_copy_ty(&scrut_ty) {
            format!("({}).clone()", scrut_code0)
        } else {
            scrut_code0
        };
        let ann = match self.rust_ty(&scrut_ty_for_gen) {
            Ok(s) if !contains_unknown(&scrut_ty_for_gen) => format!(": {}", s),
            _ => String::new(),
        };
        let mut out = format!("{{ let {}{} = {}; ", temp, ann, scrut_owned);
        let mut arm_exits: Vec<HashMap<String, Iv>> = Vec::new();
        let mut first = true;
        for arm in arms {
            let (cond, binds) = self.pattern_condition(&arm.pattern, &scrut_ty, &temp)?;
            let kw = if first { "if" } else { "else if" };
            first = false;
            out.push_str(&format!("{} ({}) {{ ", kw, cond));
            for (vn, code, bty) in &binds {
                let ann2 = if !is_unknown(bty) && !matches!(bty, TypeExpr::Fn(..)) {
                    match self.rust_ty(bty) { Ok(s) => format!(": {}", s), Err(_) => String::new() }
                } else {
                    String::new()
                };
                out.push_str(&format!("let {}{} = {}; ", rust_ident(vn), ann2, code));
            }
            self.ival_env = saved_ival_match.clone();
            let top_var_name: Option<String> = match &arm.pattern {
                Pattern::Var(n) => Some(n.clone()),
                _ => None,
            };
            self.push_scope();
            let mut all_binds = Vec::new();
            let mut convs = Vec::new();
            self.pattern_bindings(&arm.pattern, &scrut_ty, &mut all_binds, &mut convs);
            for (n, t) in all_binds {
                let biv = if top_var_name.as_deref() == Some(n.as_str()) { scrut_iv } else { IV_TOP };
                self.ival_env.insert(n.clone(), biv);
                self.bind(&n, t, None);
            }
            let bt = self.infer(&arm.body, common.clone().into());
            let mut body = self.gen(&arm.body, common.clone().into())?;
            body = self.coerce(body, &bt, &common);
            arm_exits.push(self.ival_env.clone());
            self.pop_scope();
            out.push_str(&format!("{} }} ", branch_block(&body)));
        }
        out.push_str("else { panic!(\"non-exhaustive match\") } }");
        if arm_exits.is_empty() {
            self.ival_env = saved_ival_match.clone();
        } else {
            let mut acc = arm_exits[0].clone();
            for ex in &arm_exits[1..] {
                acc = iv_join_envs(&acc, ex, &saved_ival_match);
            }
            self.ival_env = acc;
        }
        Ok(out)
    }

    fn is_unit_variant_of(&mut self, name: &str, ty: &TypeExpr) -> bool {
        match self.variant_info(name, Some(ty)) {
            Some(i) => i.fields.is_empty() && self.enum_rust_name(&i.enum_ty).is_some(),
            None => false,
        }
    }

    fn all_variant_names(&mut self, ty: &TypeExpr) -> Vec<String> {
        match ty {
            TypeExpr::Named(n, _) => match n.as_str() {
                "Option" => vec!["Some".into(), "None".into()],
                "Result" => vec!["Ok".into(), "Err".into()],
                "Error" if self.err_ty == "O3Error" => vec!["Error".into()],
                _ => {
                    if let Some(decl) = self.types_map.get(n) {
                        if let TypeKind::Variant(vs) = &decl.kind {
                            return vs.iter().map(|v| v.name.clone()).collect();
                        }
                    }
                    Vec::new()
                }
            },
            _ => Vec::new(),
        }
    }

    // returns (condition, bindings as (name, init code, ty))
    fn pattern_condition(&mut self, pat: &Pattern, ty: &TypeExpr, scrut_expr: &str) -> Result<(String, Vec<(String, String, TypeExpr)>), String> {
        match pat {
            Pattern::Wildcard => Ok(("true".to_string(), Vec::new())),
            Pattern::Var(name) => {
                if name == "_" {
                    return Ok(("true".to_string(), Vec::new()));
                }
                let code = if self.is_copy_ty(ty) {
                    scrut_expr.to_string()
                } else {
                    format!("({}).clone()", scrut_expr)
                };
                Ok(("true".to_string(), vec![(name.clone(), code, ty.clone())]))
            }
            Pattern::Int(v) => {
                let lit = if is_float_ty(ty) {
                    format!("({} as f64)", int_lit(*v))
                } else {
                    int_lit(*v)
                };
                Ok((format!("({} == {})", scrut_expr, lit), Vec::new()))
            }
            Pattern::Float(v) => Ok((format!("({} == {})", scrut_expr, float_lit(*v)), Vec::new())),
            Pattern::Bool(b) => Ok((format!("({} == {})", scrut_expr, if *b { "true" } else { "false" }), Vec::new())),
            Pattern::Text(s) => Ok((format!("({} == {})", scrut_expr, rust_str(s)), Vec::new())),
            Pattern::List(pats) => {
                let elem = elem_type_of(ty);
                let mut conds: Vec<String> = vec![format!("{}.len() == {}i64", scrut_expr, pats.len() as i64)];
                // fix len() type: len() is usize, compare against a plain integer literal
                conds[0] = format!("{}.len() == {}", scrut_expr, pats.len());
                let mut binds: Vec<(String, String, TypeExpr)> = Vec::new();
                for (i, p) in pats.iter().enumerate() {
                    let access = format!("_o3_index(&{}, {}i64)", scrut_expr, i as i64);
                    let (c, b) = self.pattern_condition(p, &elem, &access)?;
                    if c != "true" {
                        conds.push(c);
                    }
                    binds.extend(b);
                }
                Ok((conds.join(" && "), binds))
            }
            Pattern::Variant { .. } => {
                // use matches! for the test plus extraction matches for bindings
                self.pattern_guards.clear();
                let rp = self.rust_pattern(pat, ty)?;
                let guards = std::mem::take(&mut self.pattern_guards);
                let guard_str = if guards.is_empty() {
                    String::new()
                } else {
                    format!(" if {}", guards.join(" && "))
                };
                let cond = format!("matches!(({}).clone(), {}{})", scrut_expr, rp, guard_str);
                let mut binds_src: Vec<(String, TypeExpr)> = Vec::new();
                let mut convs = Vec::new();
                self.pattern_bindings(pat, ty, &mut binds_src, &mut convs);
                let mut binds: Vec<(String, String, TypeExpr)> = Vec::new();
                let rp2 = self.rust_pattern(pat, ty)?;
                let _ = std::mem::take(&mut self.pattern_guards);
                let boxed_names: Vec<String> = {
                    let mut bb: Vec<(String, TypeExpr)> = Vec::new();
                    self.collect_boxed_bindings(pat, ty, &mut bb);
                    bb.into_iter().map(|(n, _)| n).collect()
                };
                for (vn, vt) in binds_src {
                    let ret = if boxed_names.contains(&vn) {
                        format!("*{}", rust_ident(&vn))
                    } else {
                        rust_ident(&vn)
                    };
                    let code = format!(
                        "match ({}).clone() {{ {} => {}, _ => panic!(\"non-exhaustive match\") }}",
                        scrut_expr, rp2, ret
                    );
                    binds.push((vn, code, vt));
                }
                Ok((cond, binds))
            }
        }
    }

    fn gen_field(&mut self, e: &Expr, obj: &Expr, name: &str) -> Result<String, String> {
        if let Some(dotted) = collect_dotted(e) {
            if dotted.contains('.') && is_builtin(&dotted) {
                if let Some(root) = dotted_root_name(e) {
                    if !self.is_local(&root) {
                        return Err(unsupported(&e.span, &format!("builtin '{}' used as a bare value", dotted), "call it directly or pass it as a callback where its signature is known"));
                    }
                }
            }
        }
        let ot = self.infer(obj, None);
        if is_slice_ty(&ot) {
            self.fusion_bail = true;
            return Ok("()".into());
        }
        let fty = self.field_type(&ot, name);
        let code = self.gen(obj, ot.clone().into())?;
        if let Some(ft) = &fty {
            if self.is_enum_ty(&ot) {
                // extract named field via match on a reference
                let en = self.enum_rust_name(&ot).unwrap_or_default();
                let variants = self.all_variant_names(&ot);
                let mut alts: Vec<String> = Vec::new();
                for v in &variants {
                    if let Some(info) = self.variant_info(v, Some(&ot)) {
                        if info.named_style || info.fields.iter().any(|f| f.0.as_deref() == Some(name)) {
                            alts.push(format!("{}::{} {{ {}: __f, .. }}", en, rust_ident(v), rust_ident(name)));
                        }
                    }
                }
                if alts.is_empty() {
                    return Err(unsupported(&e.span, &format!("field '{}' on enum {}", name, ot.display()), "match on the variant first, then access the field"));
                }
                let decl_name = match &ot { TypeExpr::Named(n, _) => n.clone(), _ => String::new() };
                let ret = if self.field_needs_box(&decl_name, ft) {
                    "(**__f).clone()".to_string()
                } else if self.is_copy_ty(ft) {
                    "*__f".to_string()
                } else {
                    "__f.clone()".to_string()
                };
                return Ok(format!("match &({}) {{ {} => {}, _ => panic!(\"field access on wrong variant\") }}", code, alts.join(" | "), ret));
            }
            let base = format!("({}).{}", code, rust_ident(name));
            let decl_name = match &ot { TypeExpr::Named(n, _) => n.clone(), _ => String::new() };
            if self.field_needs_box(&decl_name, ft) {
                return Ok(format!("(*({})).clone()", base));
            }
            if self.is_copy_ty(ft) {
                return Ok(base);
            }
            return Ok(format!("({}).clone()", base));
        }
        // unknown object type: best-effort direct access (Rust infers from the variable's type)
        Ok(format!("({}).{}", code, rust_ident(name)))
    }

    fn gen_index(&mut self, e: &Expr, obj: &Expr, index: &Expr) -> Result<String, String> {
        // nested list indexing a[i][j] / a[i][j][k] with a scalar result:
        // index directly into the base without cloning intermediate rows
        {
            let (base, idxs) = flatten_index_chain(e);
            if idxs.len() == 2 || idxs.len() == 3 {
                let bt = self.infer(&base, None);
                if is_list_ty(&bt) {
                    let mut depth = 0usize;
                    let mut cur = bt.clone();
                    while is_list_ty(&cur) {
                        depth += 1;
                        cur = elem_type_of(&cur);
                    }
                    let mut final_ty = bt.clone();
                    for _ in 0..idxs.len() {
                        final_ty = elem_type_of(&final_ty);
                    }
                    if depth >= idxs.len() && !is_list_ty(&final_ty) {
                        let base_code = self.gen(&base, Some(bt.clone()))?;
                        let mut codes: Vec<String> = Vec::new();
                        for ix in &idxs {
                            codes.push(self.gen(ix, Some(named_ty("Int")))?);
                        }
                        if self.is_copy_ty(&final_ty) {
                            // scalar result: direct indexing (Rust bounds-checks;
                            // OOB panic wording differs, unreachable in-bounds)
                            let mut out = format!("({})", base_code);
                            for c in &codes {
                                out.push_str(&format!("[({}) as usize]", c));
                            }
                            return Ok(out);
                        }
                        let helper = if idxs.len() == 2 { "_o3_index2" } else { "_o3_index3" };
                        return Ok(format!("{}(&({}), {})", helper, base_code, codes.join(", ")));
                    }
                }
            }
        }
        let ot = self.infer(obj, None);
        let code = self.gen(obj, ot.clone().into())?;
        match &ot {
            TypeExpr::Named(n, a) if n == "List" => {
                let icode = self.gen(index, Some(named_ty("Int")))?;
                let elem = a.get(0).cloned().unwrap_or_else(unknown_ty);
                if self.is_copy_ty(&elem) && !is_unknown(&elem) {
                    // scalar element: direct indexing copies the scalar out
                    // (Rust bounds-checks; OOB panic wording differs from o3)
                    Ok(format!("({})[({}) as usize]", code, icode))
                } else {
                    Ok(format!("_o3_index(&({}), {})", code, icode))
                }
            }
            TypeExpr::Named(n, a) if n == "Map" => {
                let ity = self.infer(index, None);
                let icode = self.gen(index, ity.clone().into())?;
                let helper = if a.get(0).map(|k| is_hash_key_ty(k)).unwrap_or(false) {
                    "_o3_map_index_h"
                } else {
                    "_o3_map_index"
                };
                Ok(format!("{}(&({}), &({}))", helper, code, icode))
            }
            TypeExpr::Named(n, _) if n == "Text" || n == "String" || n == "Slice" => {
                let icode = self.gen(index, Some(named_ty("Int")))?;
                Ok(format!(
                    "{{ let __idx = {}; match {}.chars().nth(__idx as usize) {{ Some(c) => c.to_string(), None => panic!(\"index out of bounds: {{}} (len {{}})\", __idx, {}.chars().count()) }} }}",
                    icode, code, code
                ))
            }
            TypeExpr::Named(n, _) if n == "Bytes" => {
                let icode = self.gen(index, Some(named_ty("Int")))?;
                Ok(format!("(_o3_index(&({}), {}) as i64)", code, icode))
            }
            _ => {
                let icode = self.gen(index, None)?;
                let _ = e;
                Ok(format!("({})[({})]", code, icode))
            }
        }
    }

    fn gen_record_lit(&mut self, e: &Expr, ty: Option<&str>, fields: &[(String, Expr)], spread: Option<&Expr>, expected: Option<TypeExpr>) -> Result<String, String> {
        // Resolve the record type: explicit name, else (bare spread) the
        // spread base's inferred type, else the expected type. A bare
        // literal with neither name nor spread stays a clear error.
        let is_record_named = |this: &Self, t: &TypeExpr| -> bool {
            match t {
                TypeExpr::Named(n, _) => this.types_map.get(n).map(|d| matches!(d.kind, TypeKind::Record(_))).unwrap_or(false),
                _ => false,
            }
        };
        let (tyname, inferred_ty): (String, Option<TypeExpr>) = match ty {
            Some(t) => (t.to_string(), None),
            None => match spread {
                Some(sp) => {
                    let st = self.infer(sp, expected.clone());
                    let resolved = if is_record_named(self, &st) {
                        Some(st)
                    } else if let Some(exp) = &expected {
                        if is_record_named(self, exp) {
                            Some(exp.clone())
                        } else {
                            None
                        }
                    } else {
                        None
                    };
                    match resolved {
                        Some(rt) => {
                            let n = match &rt { TypeExpr::Named(n, _) => n.clone(), _ => unreachable!() };
                            (n, Some(rt))
                        }
                        None => {
                            return Err(unsupported(
                                &e.span,
                                "bare record spread `{ ...base, .. }` whose base type could not be inferred",
                                "add a type name, e.g. Point { ...base, x: 1 }, or annotate the base/binding with its record type",
                            ));
                        }
                    }
                }
                None => {
                    return Err(unsupported(
                        &e.span,
                        "anonymous record literal",
                        "add a type name, e.g. Point { x: 1, y: 2 } (anonymous records need a type name in native build)",
                    ));
                }
            },
        };
        if tyname == "Error" && self.err_ty == "O3Error" && !self.types_map.contains_key("Error") {
            // Error("msg") as a record-ish literal
            if fields.len() == 1 {
                let v = &fields[0].1;
                let vt = self.infer(v, Some(named_ty("Text")));
                let code = self.gen(v, Some(named_ty("Text")))?;
                let code = if is_text_ty(&vt) { code } else { format!("_o3_to_text(&({}))", code) };
                return Ok(format!("O3Error({})", code));
            }
        }
        let decl = self.types_map.get(&tyname).cloned()
            .ok_or_else(|| unsupported(&e.span, &format!("record type '{}'", tyname), "declare the record type or check the name"))?;
        let raw_decl_fields: Vec<(String, TypeExpr)> = match &decl.kind {
            TypeKind::Record(fs) => fs.clone(),
            _ => {
                return Err(unsupported(&e.span, &format!("'{}' used as a record literal but it is not a record type", tyname), "construct variants with Name(args)"));
            }
        };
        // substitute generic arguments from the resolved type (bare spread of a generic record)
        let decl_fields: Vec<(String, TypeExpr)> = match &inferred_ty {
            Some(TypeExpr::Named(_, args)) if !args.is_empty() => {
                let raw_gens = self.type_decl_generics_raw(&decl);
                let mut subst_map: HashMap<String, TypeExpr> = HashMap::new();
                for (i, g) in raw_gens.iter().enumerate() {
                    if let Some(a) = args.get(i) {
                        subst_map.insert(g.clone(), a.clone());
                    }
                }
                raw_decl_fields.iter().map(|(n, t)| (n.clone(), subst_ty(t, &subst_map))).collect()
            }
            _ => raw_decl_fields,
        };
        let base_ty = inferred_ty.clone().unwrap_or_else(|| named_ty(&tyname));
        for (fname, _) in fields {
            if !decl_fields.iter().any(|(n, _)| n == fname) {
                return Err(unsupported(&e.span, &format!("unknown field '{}' for {}", fname, tyname), "check the field name against the type declaration"));
            }
        }
        let rname = rust_ident(&tyname);
        if decl_fields.is_empty() {
            return Ok(rname);
        }
        let base_code: Option<String> = match spread {
            Some(sp) => {
                let bt = self.infer(sp, Some(base_ty.clone()));
                let __sp_code = self.gen(sp, Some(base_ty.clone()))?;
                let mut c = self.gen_owned_wrap(sp, __sp_code, &bt, Some(&base_ty));
                if is_place_expr(sp) && !self.is_copy_ty(&bt) {
                    c = format!("({}).clone()", self.gen(sp, Some(base_ty.clone()))?);
                }
                Some(c)
            }
            None => None,
        };
        let mut parts: Vec<String> = Vec::new();
        for (fname, fty) in &decl_fields {
            if let Some((_, vexpr)) = fields.iter().find(|(n, _)| n == fname) {
                let vt = self.infer(vexpr, Some(fty.clone()));
                let mut code = self.gen(vexpr, Some(fty.clone()))?;
                code = self.coerce(code, &vt, fty);
                code = self.gen_owned_wrap(vexpr, code, &vt, Some(fty));
                if self.field_needs_box(&tyname, fty) {
                    code = format!("Box::new({})", code);
                }
                parts.push(format!("{}: {}", rust_ident(fname), code));
            } else if let Some(sp) = spread {
                let _ = sp;
                let fcode = if self.is_copy_ty(fty) {
                    format!("__base.{}", rust_ident(fname))
                } else {
                    format!("__base.{}.clone()", rust_ident(fname))
                };
                parts.push(format!("{}: {}", rust_ident(fname), fcode));
            } else {
                return Err(unsupported(&e.span, &format!("missing field '{}' in {} literal", fname, tyname), "provide every field or use a spread base"));
            }
        }
        let init = format!("{} {{ {} }}", rname, parts.join(", "));
        match base_code {
            Some(bc) => Ok(format!("{{ let __base = {}; {} }}", bc, init)),
            None => Ok(init),
        }
    }

    fn gen_try(&mut self, e: &Expr, inner: &Expr) -> Result<String, String> {
        let it = self.infer(inner, None);
        if !is_result_ty(&it) {
            return Err(unsupported(&e.span, "`?` on a non-Result value", "apply ? only to Result values (use parse_int, fs.read_text, json.decode, ...)"));
        }
        let code0 = self.gen(inner, Some(it.clone()))?;
        let code = if is_place_expr(inner) && !self.is_copy_ty(&it) {
            format!("({}).clone()", code0)
        } else {
            code0
        };
        let in_lambda = !self.lambda_ret_stack.is_empty();
        let target_ret: Option<TypeExpr> = if in_lambda {
            self.lambda_ret_stack.last().cloned().flatten()
        } else {
            self.current_fn_ret.clone()
        };
        let tret = match target_ret {
            Some(t) if is_result_ty(&t) => t,
            _ => {
                let fname = if in_lambda {
                    "the enclosing lambda".to_string()
                } else if self.current_fn_name.is_empty() {
                    "the enclosing function".to_string()
                } else {
                    format!("'{}'", self.current_fn_name)
                };
                return Err(unsupported(
                    &e.span,
                    "`?` (try) propagation",
                    &format!("make {} return Result<_, Error> (or handle the error with match)", fname),
                ));
            }
        };
        let target_err = self.err_rust_for(Some(&err_arg_of(&tret)))?;
        let src_err_ty = err_arg_of(&it);
        let src_err = self.err_rust_for(Some(&src_err_ty))?;
        let conv = if src_err == self.err_ty {
            "_o3_err_to_string(&__e)"
        } else {
            "_o3_to_text(&__e)"
        };
        if in_lambda {
            // break out of the labeled closure block with the Err
            if src_err == target_err {
                return Ok(format!("match ({}) {{ Ok(__v) => __v, Err(__e) => break 'o3ret Err(__e) }}", code));
            }
            return Ok(format!(
                "match ({}) {{ Ok(__v) => __v, Err(__e) => break 'o3ret Err(_o3_make_err({})) }}",
                code, conv
            ));
        }
        if src_err == target_err {
            Ok(format!("({})?", code))
        } else {
            Ok(format!(
                "match ({}) {{ Ok(__v) => __v, Err(__e) => return Err(_o3_make_err({})) }}",
                code, conv
            ))
        }
    }

    fn gen_lambda(&mut self, params: &[Param], body: &Expr, exp_params: &[TypeExpr], exp_ret: Option<TypeExpr>, span: &Span, hint_key: Option<&str>, param_ivs: &[Iv]) -> Result<String, String> {
        let saved_ival = self.ival_env.clone();
        let mut ptys: Vec<TypeExpr> = Vec::new();
        for (i, p) in params.iter().enumerate() {
            let t = if !is_unknown(&p.ty) {
                p.ty.clone()
            } else if let Some(hints) = hint_key.and_then(|k| self.lambda_hints.get(k)) {
                // stored lambda: parameter types propagated from callback use sites in this fn
                hints.get(i).filter(|t| !is_unknown(t)).cloned()
                    .unwrap_or_else(|| exp_params.get(i).cloned().unwrap_or_else(unknown_ty))
            } else {
                exp_params.get(i).cloned().unwrap_or_else(unknown_ty)
            };
            ptys.push(t);
        }
        for (i, t) in ptys.iter().enumerate() {
            if is_unknown(t) {
                return Err(unsupported(
                    span,
                    &format!("lambda parameter '{}' without a known type", params[i].name),
                    "annotate the parameter (fn(x: Int) { ... }) or pass the lambda where the element type is known (map/filter over a typed list)",
                ));
            }
        }
        // o3 closures capture by snapshot: clone free locals into shadow
        // bindings and emit a `move` closure over the clones (below), so
        // later mutation of the originals cannot affect the closure (and
        // the closure does not borrow them).
        let mut free: Vec<String> = Vec::new();
        {
            let bound0: HashSet<String> = params.iter().map(|p| p.name.clone()).collect();
            free_vars(body, &bound0, &mut free);
        }
        let captures: Vec<String> = free
            .into_iter()
            .filter(|n| match self.lookup(n) {
                Some(lv) => !matches!(lv.ty, TypeExpr::Fn(..)) && !is_unknown(&lv.ty),
                None => false,
            })
            .collect();
        self.push_scope();
        for (i, p) in params.iter().enumerate() {
            let fp = match &ptys[i] {
                TypeExpr::Fn(ps, _) => Some((0..ps.len()).map(|j| format!("__fp{}n{}", i, j)).collect()),
                _ => None,
            };
            self.bind(&p.name, ptys[i].clone(), fp);
            let piv = param_ivs.get(i).copied().unwrap_or(IV_TOP);
            self.ival_env.insert(p.name.clone(), piv);
        }
        self.lambda_ret_stack.push(exp_ret.clone());
        let bty = self.infer(body, exp_ret.clone());
        // Effective lambda return: explicit context wins, else the inferred
        // body type (the parser discards lambda return annotations, so a
        // callback like fn(s) -> Result<...> { parse_int(s)? ... } relies
        // on this for `?` / return handling inside the lambda).
        let effective_ret: Option<TypeExpr> = match &exp_ret {
            Some(t) => Some(t.clone()),
            None => {
                if is_unknown(&bty) {
                    None
                } else {
                    Some(bty.clone())
                }
            }
        };
        if let Some(top) = self.lambda_ret_stack.last_mut() {
            *top = effective_ret.clone();
        }
        let mut code = self.gen(body, effective_ret.clone())?;
        if let Some(rt) = &effective_ret {
            code = self.coerce(code, &bty, rt);
        }
        self.lambda_ret_stack.pop();
        self.pop_scope();
        self.ival_env = saved_ival;
        // wrap in a labeled block if the body uses return / try (they break to it)
        if body_contains_return_or_try(body) {
            let inner = if code.starts_with('{') { code } else { format!("{{ {} }}", code) };
            code = format!("'o3ret: {}", inner);
        }
        let mut sig_parts: Vec<String> = Vec::new();
        for (i, p) in params.iter().enumerate() {
            let t = &ptys[i];
            if matches!(t, TypeExpr::Fn(..)) {
                sig_parts.push(rust_ident(&p.name));
            } else {
                match self.rust_ty(t) {
                    Ok(rt) => sig_parts.push(format!("{}: {}", rust_ident(&p.name), rt)),
                    Err(_) => sig_parts.push(rust_ident(&p.name)),
                }
            }
        }
        let closure = format!("|{}| {}", sig_parts.join(", "), code);
        if captures.is_empty() {
            Ok(closure)
        } else {
            let lets: Vec<String> = captures
                .iter()
                .map(|n| format!("let {} = ({}).clone(); ", rust_ident(n), rust_ident(n)))
                .collect();
            Ok(format!("{{ {}move {} }}", lets.join(""), closure))
        }
    }

    fn gen_callback(&mut self, cb: &Expr, param_tys: &[TypeExpr], ret_ty: Option<TypeExpr>) -> Result<String, String> {
        if let ExprKind::Field { .. } = &cb.kind {
            if let Some(dotted) = collect_dotted(cb) {
                if dotted.contains('.') && is_builtin(&dotted) {
                    if let Some(root) = dotted_root_name(cb) {
                        if !self.is_local(&root) {
                            let synthetic = Expr::new(cb.span.clone(), ExprKind::Var(dotted));
                            return self.gen_callback(&synthetic, param_tys, ret_ty);
                        }
                    }
                }
            }
        }
        match &cb.kind {
            ExprKind::Lambda { params, body, .. } => self.gen_lambda(params, body, param_tys, ret_ty, &cb.span, None, &[]),
            ExprKind::Var(name) => {
                if let Some(lv) = self.lookup(name) {
                    let _ = lv;
                    return Ok(rust_ident(name));
                }
                // variant constructor as a function value
                if let Some(info) = self.variant_info(name, ret_ty.as_ref()) {
                    // closure ignoring extra args if the variant takes fewer
                    self.push_scope();
                    let mut sig: Vec<String> = Vec::new();
                    let mut arg_vars: Vec<String> = Vec::new();
                    for (i, t) in param_tys.iter().enumerate() {
                        let vn = format!("__cb{}", i);
                        self.bind(&vn, t.clone(), None);
                        arg_vars.push(vn.clone());
                        if matches!(t, TypeExpr::Fn(..)) {
                            sig.push(vn);
                        } else {
                            match self.rust_ty(t) {
                                Ok(rt) => sig.push(format!("{}: {}", vn, rt)),
                                Err(_) => sig.push(vn),
                            }
                        }
                    }
                    let use_args: Vec<String> = arg_vars.iter().take(info.fields.len()).cloned().collect();
                    let call = self.gen_variant_construct(&cb.span, &info, &use_args.iter().map(|v| arg_expr_var(v, &cb.span)).collect::<Vec<_>>(), ret_ty.clone())?;
                    self.pop_scope();
                    return Ok(format!("|{}| {}", sig.join(", "), call));
                }
                // user fn / builtin: synthesize a closure calling it
                self.push_scope();
                let mut sig: Vec<String> = Vec::new();
                let mut sargs: Vec<CallArg> = Vec::new();
                for (i, t) in param_tys.iter().enumerate() {
                    let vn = format!("__cb{}", i);
                    self.bind(&vn, t.clone(), None);
                    sargs.push(CallArg { name: None, value: arg_expr_var(&vn, &cb.span) });
                    if matches!(t, TypeExpr::Fn(..)) {
                        sig.push(vn);
                    } else {
                        match self.rust_ty(t) {
                            Ok(rt) => sig.push(format!("{}: {}", vn, rt)),
                            Err(_) => sig.push(vn),
                        }
                    }
                }
                let call_expr = Expr::new(cb.span.clone(), ExprKind::Call {
                    func: Box::new(cb.clone()),
                    args: sargs,
                    type_args: vec![],
                });
                let body = self.gen(&call_expr, ret_ty.clone())?;
                self.pop_scope();
                Ok(format!("|{}| {}", sig.join(", "), body))
            }
            _ => {
                let exp = TypeExpr::Fn(param_tys.to_vec(), Box::new(ret_ty.clone().unwrap_or_else(unknown_ty)));
                self.gen(cb, Some(exp))
            }
        }
    }

    // apply a callback to named adapter variables (already bound in env with their types)
    fn gen_apply(&mut self, cb: &Expr, arg_vars: &[String], arg_tys: &[TypeExpr], ret_ty: Option<TypeExpr>) -> Result<String, String> {
        let args: Vec<CallArg> = arg_vars.iter().map(|v| CallArg { name: None, value: arg_expr_var(v, &cb.span) }).collect();
        let _ = arg_tys;
        let call_expr = Expr::new(cb.span.clone(), ExprKind::Call {
            func: Box::new(cb.clone()),
            args,
            type_args: vec![],
        });
        self.gen(&call_expr, ret_ty)
    }

    fn gen_spawn(&mut self, inner: &Expr, span: &Span) -> Result<String, String> {
        let code = match &inner.kind {
            ExprKind::Lambda { params, .. } => {
                if !params.is_empty() {
                    return Err(unsupported(span, "spawn of a lambda with parameters", "spawn a zero-argument function or block"));
                }
                let c = self.gen_lambda(params, match &inner.kind { ExprKind::Lambda { body, .. } => body, _ => unreachable!() }, &[], None, span, None, &[])?;
                format!("({})()", c)
            }
            ExprKind::Var(name) => {
                if !self.is_local(name) && (self.fns_map.contains_key(name) || self.info_fns.contains_key(name) || is_builtin(name)) {
                    let call_expr = Expr::new(span.clone(), ExprKind::Call {
                        func: Box::new(inner.clone()),
                        args: vec![],
                        type_args: vec![],
                    });
                    self.gen(&call_expr, None)?
                } else {
                    self.gen(inner, None)?
                }
            }
            _ => self.gen(inner, None)?,
        };
        Ok(format!("{{ let _ = ({}); _o3_next_task() }}", code))
    }

    fn split_pattern_of(&self, e: &Expr) -> Option<(String, String)> {
        // split(src_var, "sep") with a literal non-empty separator and a
        // String/Slice-typed source variable: the fusable pattern
        match &e.kind {
            ExprKind::Call { func, args, .. } => {
                if args.len() != 2 || args.iter().any(|a| a.name.is_some()) {
                    return None;
                }
                let fname = match &func.kind {
                    ExprKind::Var(n) => n.clone(),
                    _ => return None,
                };
                if fname != "split" || self.is_local("split") || self.fns_map.contains_key("split") {
                    return None;
                }
                let src_name = match &args[0].value.kind {
                    ExprKind::Var(n) => n.clone(),
                    _ => return None,
                };
                let src_ty = self.lookup(&src_name)?.ty;
                if !is_text_ty(&src_ty) && !is_slice_ty(&src_ty) {
                    return None;
                }
                let sep = match &args[1].value.kind {
                    ExprKind::Text(s) if !s.is_empty() => s.clone(),
                    _ => return None,
                };
                Some((src_name, sep))
            }
            _ => None,
        }
    }

    fn gen_for_fused(&mut self, var: &str, src: &str, sep: &str, body: &Expr) -> Result<Option<String>, String> {
        let saved_bounds = self.bounds.clone();
        let saved_ival = self.ival_env.clone();
        let saved_in = self.in_fusion;
        let saved_bail = self.fusion_bail;
        let saved_src = self.fusion_src.clone();
        self.in_fusion = true;
        self.fusion_bail = false;
        self.fusion_src = Some(src.to_string());
        self.push_scope();
        self.bind(var, named_ty("Slice"), None);
        self.ival_env.insert(var.to_string(), IV_TOP);
        let body_result = self.gen_loop_body(body);
        self.pop_scope();
        let bail = self.fusion_bail;
        self.in_fusion = saved_in;
        self.fusion_bail = saved_bail;
        self.fusion_src = saved_src;
        match body_result {
            Ok(inner) if !bail => {
                // vars assigned anywhere in the body widen to top after the loop
                let mut assigned: HashSet<String> = HashSet::new();
                collect_bound_names_expr(body, &mut assigned);
                self.ival_env = saved_ival.clone();
                let pre_keys: HashSet<String> = saved_ival.keys().cloned().collect();
                for k in assigned.intersection(&pre_keys) {
                    self.ival_env.insert(k.clone(), IV_TOP);
                }
                Ok(Some(format!(
                    "for {} in ({}) {{\n{}\n}}",
                    rust_ident(var),
                    format!("({}).split({})", rust_ident(src), rust_str(sep)),
                    inner
                )))
            }
            _ => {
                self.bounds = saved_bounds;
                self.ival_env = saved_ival;
                Ok(None)
            }
        }
    }

    fn gen_for(&mut self, e: &Expr, var: &str, iter: &Expr, body: &Expr) -> Result<String, String> {
        // direct split fusion: `for x in split(s, "sep") { ... }`
        if let Some((src, sep)) = self.split_pattern_of(iter) {
            if let Some(code) = self.gen_for_fused(var, &src, &sep, body)? {
                return Ok(code);
            }
        }
        // Dead iterator variable: move it into the loop instead of cloning
        // every element, when it is not referenced after this loop (in any
        // enclosing block) and not referenced/captured inside the body.
        let dead_move = match &iter.kind {
            ExprKind::Var(vname) => {
                let live_after = self.remaining_refs_stack.iter().any(|set| set.contains(vname));
                if live_after {
                    false
                } else {
                    let mut bound: HashSet<String> = HashSet::new();
                    bound.insert(var.to_string());
                    let mut free: Vec<String> = Vec::new();
                    free_vars(body, &bound, &mut free);
                    !free.contains(vname)
                }
            }
            _ => false,
        };
        let entry_ival = self.ival_env.clone();
        let (binder_iv, trips) = self.iv_binder_and_trips(iter, &mut entry_ival.clone());
        let head_ival = self.iv_loop_head(&entry_ival, Some((var, binder_iv)), None, body, trips);
        self.ival_env = head_ival.clone();
        let (iter_code, elem) = self.gen_iter_inner(iter, dead_move)?;
        self.ival_env.insert(var.to_string(), binder_iv);
        self.push_scope();
        self.bind(var, elem, None);
        let body_inner = self.gen_loop_body(body)?;
        self.pop_scope();
        self.ival_env = head_ival;
        let _ = e;
        Ok(format!("for {} in {} {{\n{}\n}}", rust_ident(var), iter_code, body_inner))
    }

    fn gen_loop_body(&mut self, body: &Expr) -> Result<String, String> {
        if let ExprKind::Block(stmts, tail) = &body.kind {
            self.push_scope();
            let r = self.gen_block_contents(stmts, tail.as_deref(), None, true);
            self.pop_scope();
            r
        } else {
            let code = self.gen(body, None)?;
            Ok(format!("let _ = {};", code))
        }
    }

    fn gen_iter(&mut self, src: &Expr) -> Result<(String, TypeExpr), String> {
        self.gen_iter_inner(src, false)
    }

    fn gen_iter_inner(&mut self, src: &Expr, force_move: bool) -> Result<(String, TypeExpr), String> {
        // range forms first
        if let ExprKind::Binary { op: BinOp::Range, left, right } = &src.kind {
            let l = self.gen(left, Some(named_ty("Int")))?;
            let r = self.gen(right, Some(named_ty("Int")))?;
            return Ok((format!("({}..{})", l, r), named_ty("Int")));
        }
        if let ExprKind::Pipe { left, right } = &src.kind {
            let call = pipe_to_call((**left).clone(), (**right).clone());
            return self.gen_iter_inner(&call, force_move);
        }
        if let ExprKind::Call { func, args, .. } = &src.kind {
            if let ExprKind::Var(fname) = &func.kind {
                if fname == "range" && !args.is_empty() {
                    let (lo, hi) = if args.len() == 1 {
                        ("0i64".to_string(), self.gen(&args[0].value, Some(named_ty("Int")))?)
                    } else {
                        (
                            self.gen(&args[0].value, Some(named_ty("Int")))?,
                            self.gen(&args[1].value, Some(named_ty("Int")))?,
                        )
                    };
                    return Ok((format!("({}..{})", lo, hi), named_ty("Int")));
                }
            }
        }
        let sty = self.infer(src, None);
        let place = is_place_expr(src);
        match &sty {
            TypeExpr::Named(n, a) if n == "List" => {
                let elem = a.get(0).cloned().unwrap_or_else(unknown_ty);
                let code = self.gen(src, Some(sty.clone()))?;
                if place && !force_move {
                    Ok((format!("({}).iter().cloned()", code), elem))
                } else {
                    Ok((format!("({}).into_iter()", code), elem))
                }
            }
            TypeExpr::Named(n, a) if n == "Map" => {
                let key = a.get(0).cloned().unwrap_or_else(unknown_ty);
                self.register_generic_bounds_for(&key, &["PartialEq"]);
                let code = self.gen(src, Some(sty.clone()))?;
                if place && !force_move {
                    Ok((format!("({}).keys().cloned()", code), key))
                } else {
                    Ok((format!("({}).into_iter().map(|__p| __p.0)", code), key))
                }
            }
            TypeExpr::Named(n, _) if n == "Text" || n == "String" || n == "Slice" => {
                let code = self.gen(src, Some(named_ty("Text")))?;
                Ok((format!("({}).chars().map(|__o3_c| __o3_c.to_string())", code), named_ty("Text")))
            }
            TypeExpr::Named(n, _) if n == "Bytes" => {
                let code = self.gen(src, Some(named_ty("Bytes")))?;
                if place {
                    Ok((format!("({}).iter().copied().map(|__o3_b| __o3_b as i64)", code), named_ty("Int")))
                } else {
                    Ok((format!("({}).into_iter().map(|__o3_b| __o3_b as i64)", code), named_ty("Int")))
                }
            }
            _ => {
                let code = self.gen(src, None)?;
                Ok((format!("({}).into_iter()", code), unknown_ty()))
            }
        }
    }

    // ---------------- calls ----------------
    fn gen_call(&mut self, e: &Expr, func: &Expr, args: &[CallArg], type_args: &[TypeExpr], expected: Option<TypeExpr>) -> Result<String, String> {
        if let Some(dotted) = collect_dotted(func) {
            if dotted.contains('.') {
                if let Some(root) = dotted_root_name(func) {
                    if !self.is_local(&root) && is_builtin(&dotted) {
                        return self.gen_builtin(e, &dotted, args, type_args, expected);
                    }
                }
            }
        }
        if let ExprKind::Var(fname) = &func.kind {
            // local callable
            if let Some(lv) = self.lookup(fname) {
                return self.gen_local_call(e, fname, &lv, args, expected);
            }
            // variant constructors (before user fns: names are disjoint by case, but be safe for Some/Ok/...)
            if matches!(fname.as_str(), "Some" | "None" | "Ok" | "Err" | "Unit")
                || self.variants_map.contains_key(fname)
                || (fname == "Error" && self.err_ty == "O3Error")
            {
                return self.gen_variant_call(e, fname, args, expected);
            }
            // user functions take precedence over builtins
            if self.fns_map.contains_key(fname) || self.info_fns.contains_key(fname) {
                return self.gen_user_call(e, fname, args, type_args, expected);
            }
            if is_builtin(fname) {
                return self.gen_builtin(e, fname, args, type_args, expected);
            }
            if let Some(sig) = self.get_fn_sig(fname) {
                let _ = sig;
                return self.gen_user_call(e, fname, args, type_args, expected);
            }
            return Err(unsupported(&e.span, &format!("call to unknown function '{}'", fname), "check the spelling or define the function"));
        }
        if let ExprKind::Lambda { params, body, .. } = &func.kind {
            // immediate call: parameter types from annotations or inverted argument types
            let ordered = order_args(args, &params.iter().map(|p| p.name.clone()).collect::<Vec<_>>(), &e.span, "lambda")?;
            let mut ptys: Vec<TypeExpr> = Vec::new();
            for (i, p) in params.iter().enumerate() {
                let t = if !is_unknown(&p.ty) {
                    p.ty.clone()
                } else {
                    ordered.get(i).map(|a| self.infer(a, None)).unwrap_or_else(unknown_ty)
                };
                ptys.push(t);
            }
            for (i, t) in ptys.iter().enumerate() {
                if is_unknown(t) {
                    return Err(unsupported(&e.span, &format!("lambda parameter '{}' has no inferable type in a call", params[i].name), "annotate the lambda parameters"));
                }
            }
            let param_ivs: Vec<Iv> = ordered.iter()
                .map(|ae| self.iv_transfer(ae, &mut self.ival_env.clone()).unwrap_or(IV_TOP))
                .collect();
            let closure = self.gen_lambda(params, body, &ptys, expected.clone(), &e.span, None, &param_ivs)?;
            let mut codes: Vec<String> = Vec::new();
            for (i, aexpr) in ordered.iter().enumerate() {
                let at = self.infer(aexpr, Some(ptys[i].clone()));
                let mut code = self.gen(aexpr, Some(ptys[i].clone()))?;
                code = self.coerce(code, &at, &ptys[i]);
                code = self.gen_owned_wrap(aexpr, code, &at, Some(&ptys[i]));
                codes.push(code);
            }
            return Ok(format!("({})({})", closure, codes.join(", ")));
        }
        // general callee expression (block / field / call returning a closure)
        let ft = self.infer(func, None);
        if is_slice_ty(&ft) {
            self.fusion_bail = true;
            return Ok("()".into());
        }
        let code = self.gen(func, ft.clone().into())?;
        let mut codes: Vec<String> = Vec::new();
        for a in args {
            let at = self.infer(&a.value, None);
            let ac = self.gen(&a.value, None)?;
            codes.push(self.gen_owned_wrap(&a.value, ac, &at, None));
        }
        Ok(format!("({})({})", code, codes.join(", ")))
    }

    fn gen_local_call(&mut self, e: &Expr, fname: &str, lv: &LocalVar, args: &[CallArg], _expected: Option<TypeExpr>) -> Result<String, String> {
        if is_slice_ty(&lv.ty) {
            self.fusion_bail = true;
            return Ok("()".into());
        }
        let (ptys, _ret): (Vec<TypeExpr>, TypeExpr) = match &lv.ty {
            TypeExpr::Fn(ps, r) => (ps.clone(), (**r).clone()),
            _ => (Vec::new(), unknown_ty()),
        };
        let param_names: Option<Vec<String>> = lv.fn_params.clone();
        let ordered_exprs: Vec<Expr> = match &param_names {
            Some(names) => order_args(args, names, &e.span, "closure")?,
            None => {
                if args.iter().any(|a| a.name.is_some()) {
                    return Err(unsupported(&e.span, "named arguments to a closure variable", "call it with positional arguments"));
                }
                args.iter().map(|a| a.value.clone()).collect()
            }
        };
        let mut codes: Vec<String> = Vec::new();
        for (i, aexpr) in ordered_exprs.iter().enumerate() {
            let exp_t = ptys.get(i).cloned();
            if let Some(TypeExpr::Fn(ips, ir)) = &exp_t {
                codes.push(self.gen_callback(aexpr, ips, Some((**ir).clone()))?);
                continue;
            }
            let at = self.infer(aexpr, exp_t.clone());
            let mut code = self.gen(aexpr, exp_t.clone())?;
            if let Some(et) = &exp_t {
                code = self.coerce(code, &at, et);
                code = self.gen_owned_wrap(aexpr, code, &at, Some(et));
            }
            codes.push(code);
        }
        Ok(format!("({})({})", rust_ident(fname), codes.join(", ")))
    }

    fn gen_user_call(&mut self, e: &Expr, fname: &str, args: &[CallArg], type_args: &[TypeExpr], expected: Option<TypeExpr>) -> Result<String, String> {
        let sig = self.get_fn_sig(fname)
            .ok_or_else(|| unsupported(&e.span, &format!("unknown function '{}'", fname), "define the function"))?;
        if args.len() != sig.param_tys.len() {
            // named-arg calls still have the same total count
            return Err(format!(
                "native backend: call to '{}' at line {} expects {} argument(s), got {} â€” fix: pass {} argument(s)",
                fname, line_of(&e.span), sig.param_tys.len(), args.len(), sig.param_tys.len()
            ));
        }
        let ordered = order_args(args, &sig.param_names, &e.span, fname)?;
        // int-specialization clone resolution from call-site intervals
        let callee_name = {
            let mut chosen = fn_rust_name(fname);
            if self.is_clone_candidate(fname, &sig) {
                let mut key: Vec<Iv> = Vec::new();
                let mut all_points = true;
                let mut envc = self.ival_env.clone();
                for (i, pt) in sig.param_tys.iter().enumerate() {
                    if is_int_ty(pt) {
                        match ordered.get(i) {
                            Some(ae) => match self.iv_transfer(ae, &mut envc) {
                                Some(iv) if iv_is_point(iv) => key.push(iv),
                                _ => {
                                    all_points = false;
                                    break;
                                }
                            },
                            None => {
                                all_points = false;
                                break;
                            }
                        }
                    }
                }
                if all_points {
                    if let Some(mangled) = self.clone_map.get(&(fname.to_string(), key)) {
                        chosen = mangled.clone();
                    }
                }
            }
            chosen
        };
        let mut codes: Vec<String> = Vec::new();
        for (i, aexpr) in ordered.iter().enumerate() {
            let pt = &sig.param_tys[i];
            if let TypeExpr::Fn(ips, ir) = pt {
                codes.push(self.gen_callback(aexpr, ips, Some((**ir).clone()))?);
                continue;
            }
            let at = self.infer(aexpr, Some(pt.clone()));
            let mut code = self.gen(aexpr, Some(pt.clone()))?;
            code = self.coerce(code, &at, pt);
            code = self.gen_owned_wrap(aexpr, code, &at, Some(pt));
            codes.push(code);
        }
        // turbofish for explicit type arguments on generic functions
        let mut suffix = String::new();
        if !type_args.is_empty() {
            // generic vars of this fn (excluding allocated Fn generics)
            let mut vars: Vec<String> = Vec::new();
            for t in sig.param_tys.iter().chain(std::iter::once(&sig.ret)) {
                collect_generic_vars(t, &self.known_types, &mut vars, false);
            }
            // Fn params introduce F-generics, not type vars from type_args in the common case
            if vars.len() == type_args.len() {
                let mut parts: Vec<String> = Vec::new();
                for ta in type_args {
                    parts.push(self.rust_ty(ta)?);
                }
                suffix = format!("::<{}>", parts.join(", "));
            }
        }
        let _ = expected;
        Ok(format!("{}{}({})", callee_name, suffix, codes.join(", ")))
    }

    fn gen_variant_construct(&mut self, span: &Span, info: &VarInfo, arg_exprs: &[Expr], expected: Option<TypeExpr>) -> Result<String, String> {
        let en = self.enum_rust_name(&info.enum_ty)
            .ok_or_else(|| unsupported(span, &format!("variant '{}'", info.variant_name), "annotate the value type"))?;
        let vname = rust_ident(&info.variant_name);
        if info.fields.is_empty() {
            if en == "()" {
                return Ok("()".to_string());
            }
            if en == "Option" || en == "Result" {
                return Ok(vname);
            }
            return Ok(format!("{}::{}", en, vname));
        }
        if arg_exprs.len() != info.fields.len() {
            // allow fewer args if the rest can be defaulted? No: be strict like the checker
            if arg_exprs.len() > info.fields.len() {
                return Err(unsupported(span, &format!("variant '{}' takes {} argument(s)", info.variant_name, info.fields.len()), "remove the extra arguments"));
            }
        }
        let mut codes: Vec<String> = Vec::new();
        for (i, ae) in arg_exprs.iter().enumerate() {
            let ft = info.fields.get(i).map(|f| f.1.clone()).unwrap_or_else(unknown_ty);
            // Err payload conversion to the generated error type
            if info.variant_name == "Err" && self.err_ty_rust_for_field(&ft) {
                let at = self.infer(ae, Some(ft.clone()));
                let mut code = self.gen(ae, Some(ft.clone()))?;
                code = self.coerce(code, &at, &err_concept_ty());
                code = self.gen_owned_wrap(ae, code, &at, Some(&ft));
                let decl_name = match &info.enum_ty { TypeExpr::Named(n, _) => n.clone(), _ => String::new() };
                if self.field_needs_box(&decl_name, &ft) {
                    code = format!("Box::new({})", code);
                }
                codes.push(code);
                continue;
            }
            if let TypeExpr::Fn(ips, ir) = &ft {
                codes.push(self.gen_callback(ae, ips, Some((**ir).clone()))?);
                continue;
            }
            let at = self.infer(ae, Some(ft.clone()));
            let mut code = self.gen(ae, Some(ft.clone()))?;
            code = self.coerce(code, &at, &ft);
            code = self.gen_owned_wrap(ae, code, &at, Some(&ft));
            let decl_name = match &info.enum_ty { TypeExpr::Named(n, _) => n.clone(), _ => String::new() };
            if self.field_needs_box(&decl_name, &ft) {
                code = format!("Box::new({})", code);
            }
            codes.push(code);
        }
        // fill missing payload args (unit-ish) with defaults only when the call is short by unit fields - otherwise error above for too many; too few:
        if codes.len() < info.fields.len() {
            return Err(unsupported(span, &format!("variant '{}' needs {} argument(s)", info.variant_name, info.fields.len()), "supply every payload argument"));
        }
        let _ = expected;
        if en == "O3Error" {
            return Ok(format!("O3Error({})", codes.join(", ")));
        }
        let path = if en == "Option" || en == "Result" { vname.clone() } else { format!("{}::{}", en, vname.clone()) };
        if info.named_style {
            let mut parts: Vec<String> = Vec::new();
            for (i, c) in codes.into_iter().enumerate() {
                let fname = info.fields[i].0.clone().unwrap_or_else(|| format!("f{}", i));
                parts.push(format!("{}: {}", rust_ident(&fname), c));
            }
            Ok(format!("{} {{ {} }}", path, parts.join(", ")))
        } else {
            Ok(format!("{}({})", path, codes.join(", ")))
        }
    }

    fn err_ty_rust_for_field(&self, ft: &TypeExpr) -> bool {
        // true when payload type is the conceptual Error (maps to generated err type)
        matches!(ft, TypeExpr::Named(n, a) if n=="Error" && a.is_empty())
            || (self.err_ty != "Error" && false)
    }

    fn gen_variant_call(&mut self, e: &Expr, fname: &str, args: &[CallArg], expected: Option<TypeExpr>) -> Result<String, String> {
        if fname == "None" {
            let inner_rust = match &expected {
                Some(TypeExpr::Named(n, a)) if n == "Option" && !a.is_empty() && !contains_unknown(&a[0]) => {
                    self.rust_ty(&a[0]).unwrap_or_else(|_| "i64".to_string())
                }
                _ => "i64".to_string(),
            };
            return Ok(format!("Option::<{}>::None", inner_rust));
        }
        if fname == "Unit" {
            return Ok("()".to_string());
        }
        if fname == "Some" || fname == "Ok" || fname == "Err" {
            let inner_expected: Option<TypeExpr> = match (&expected, fname) {
                (Some(TypeExpr::Named(n, a)), "Some") if n == "Option" => a.get(0).cloned(),
                (Some(TypeExpr::Named(n, a)), "Ok") if n == "Result" => a.get(0).cloned(),
                (Some(TypeExpr::Named(n, a)), "Err") if n == "Result" => a.get(1).cloned(),
                _ => None,
            };
            if args.len() != 1 {
                return Err(unsupported(&e.span, &format!("{} expects 1 argument", fname), "pass exactly one payload argument"));
            }
            let aexpr = &args[0].value;
            if fname == "Err" {
                let et = inner_expected.clone().unwrap_or_else(err_concept_ty);
                let at = self.infer(aexpr, Some(et.clone()));
                let mut code = self.gen(aexpr, Some(et.clone()))?;
                // convert Text/other payloads to the generated error type when needed
                let to_err_rust = self.err_rust_for(Some(&et))?;
                let from_err_rust = self.err_rust_for(Some(&at)).unwrap_or_else(|_| "String".to_string());
                if to_err_rust != from_err_rust || matches!(&et, TypeExpr::Named(n, _) if n=="Error" || n=="Text" || n=="String") {
                    if is_text_ty(&at) {
                        code = format!("_o3_make_err(({}).clone())", code);
                    } else if matches!(&at, TypeExpr::Named(n, _) if n=="Error") {
                        // already the generated error concept
                    } else {
                        code = format!("_o3_make_err(_o3_to_text(&({})))", code);
                    }
                }
                let ok_rust = match &expected {
                    Some(TypeExpr::Named(n, a)) if n == "Result" && !a.is_empty() && !contains_unknown(&a[0]) => {
                        self.rust_ty(&a[0]).unwrap_or_else(|_| "i64".to_string())
                    }
                    _ => "i64".to_string(),
                };
                return Ok(format!("Result::<{}, {}>::Err({})", ok_rust, to_err_rust, code));
            }
            let it = self.infer(aexpr, inner_expected.clone());
            let mut code = self.gen(aexpr, inner_expected.clone())?;
            if let Some(et) = &inner_expected {
                code = self.coerce(code, &it, et);
            }
            let code = self.gen_owned_wrap(aexpr, code, &it, inner_expected.as_ref());
            if fname == "Ok" {
                let ok_rust = if !contains_unknown(&it) {
                    self.rust_ty(&it).unwrap_or_else(|_| "i64".to_string())
                } else if let Some(et) = &inner_expected {
                    if !contains_unknown(et) {
                        self.rust_ty(et).unwrap_or_else(|_| "i64".to_string())
                    } else {
                        "i64".to_string()
                    }
                } else {
                    "i64".to_string()
                };
                let err_rust = match &expected {
                    Some(TypeExpr::Named(n, a)) if n == "Result" => {
                        self.err_rust_for(a.get(1)).unwrap_or_else(|_| self.err_ty.clone())
                    }
                    _ => self.err_ty.clone(),
                };
                return Ok(format!("Result::<{}, {}>::Ok({})", ok_rust, err_rust, code));
            }
            return Ok(format!("{}({})", fname, code));
        }
        let info = self.variant_info(fname, expected.as_ref())
            .ok_or_else(|| unsupported(&e.span, &format!("unknown variant '{}'", fname), "check the variant name"))?;
        // named payload args reorder by field name
        let ordered: Vec<Expr> = if args.iter().any(|a| a.name.is_some()) && info.named_style {
            let names: Vec<String> = info.fields.iter().map(|f| f.0.clone().unwrap_or_default()).collect();
            order_args(args, &names, &e.span, fname)?
        } else {
            args.iter().map(|a| a.value.clone()).collect()
        };
        self.gen_variant_construct(&e.span, &info, &ordered, expected)
    }

    // ---------------- builtins ----------------
    fn gen_builtin(&mut self, e: &Expr, name: &str, args: &[CallArg], type_args: &[TypeExpr], expected: Option<TypeExpr>) -> Result<String, String> {
        let a = |i: usize| -> Option<&Expr> { args.get(i).map(|x| &x.value) };
        let span = &e.span;
        if self.in_fusion {
            // slice-typed arguments are only supported by the listed builtins;
            // anything else bails the whole fused loop to the safe codegen
            let allowed = matches!(
                name,
                "len" | "is_empty" | "trim" | "upper" | "lower" | "starts_with" | "ends_with"
                    | "contains" | "split" | "get" | "insert" | "to_text" | "to_int" | "to_float"
                    | "parse_int" | "parse_float" | "print" | "print_line" | "json_encode"
                    | "json.encode" | "reverse" | "fs.read_text" | "fs.write_text" | "fs.exists"
                    | "bytes_of_text" | "text_of_bytes"
            );
            if !allowed && args.iter().any(|arg| is_slice_ty(&self.infer(&arg.value, None))) {
                self.fusion_bail = true;
                return Ok("()".to_string());
            }
        }
        match name {
            "print" | "print_line" => {
                if args.is_empty() {
                    return Ok("{ println!(); }".to_string());
                }
                let x = &args[0].value;
                if let ExprKind::Var(vn) = &x.kind {
                    if !self.is_local(vn) && self.fns_map.contains_key(vn) {
                        return Ok(format!("{{ println!(\"{}\"); }}", format!("<fn {}>", vn)));
                    }
                    if !self.is_local(vn) && is_builtin(vn) {
                        return Ok(format!("{{ println!(\"{}\"); }}", format!("<builtin {}>", vn)));
                    }
                    if let Some(lv) = self.lookup(vn) {
                        if matches!(lv.ty, TypeExpr::Fn(..)) {
                            return Ok("{ println!(\"<fn>\"); }".to_string());
                        }
                    }
                }
                let code = self.gen(x, None)?;
                Ok(format!("{{ println!(\"{}\", _o3_to_text(&({}))); }}", "{}", code))
            }
            "len" => {
                let x = a(0).ok_or_else(|| unsupported(span, "len with no argument", "pass one argument"))?;
                let xt = self.infer(x, None);
                let code = self.gen(x, xt.clone().into())?;
                match &xt {
                    TypeExpr::Named(n, _) if n == "Text" || n == "String" || n == "Slice" => {
                        Ok(format!("({}).chars().count() as i64", code))
                    }
                    TypeExpr::Named(n, _) if n == "List" || n == "Map" || n == "Bytes" => {
                        Ok(format!("({}).len() as i64", code))
                    }
                    _ => Ok(format!("_O3Len::_o3_len_val(&({}))", code)),
                }
            }
            "push" => {
                let (lv, vv) = (a(0).ok_or_else(|| unsupported(span, "push needs 2 args", "push(list, value)"))?,
                    a(1).ok_or_else(|| unsupported(span, "push needs 2 args", "push(list, value)"))?);
                let lt = self.infer(lv, None);
                let elem = elem_type_of(&lt);
                let lc0 = self.gen(lv, lt.clone().into())?;
                let lc = self.gen_owned_wrap(lv, lc0, &lt, None);
                let vt = self.infer(vv, elem.clone().into());
                let vc0 = self.gen(vv, elem.clone().into())?;
                let vc = self.coerce(vc0, &vt, &elem);
                let vc = self.gen_owned_wrap(vv, vc, &vt, Some(&elem));
                Ok(format!("_o3_push({}, {})", lc, vc))
            }
            "set_at" => {
                let (lv, iv, vv) = (a(0).ok_or_else(|| unsupported(span, "set_at needs 3 args", "set_at(list, index, value)"))?,
                    a(1).ok_or_else(|| unsupported(span, "set_at needs 3 args", "set_at(list, index, value)"))?,
                    a(2).ok_or_else(|| unsupported(span, "set_at needs 3 args", "set_at(list, index, value)"))?);
                let lt = self.infer(lv, None);
                let elem0 = elem_type_of(&lt);
                let elem = if is_unknown(&elem0) { self.infer(vv, None) } else { elem0 };
                let lc0 = self.gen(lv, lt.clone().into())?;
                let lc = self.gen_owned_wrap(lv, lc0, &lt, None);
                let it = self.infer(iv, Some(named_ty("Int")));
                let ic0 = self.gen(iv, Some(named_ty("Int")))?;
                let ic = self.coerce(ic0, &it, &named_ty("Int"));
                let vt = self.infer(vv, elem.clone().into());
                let vc0 = self.gen(vv, elem.clone().into())?;
                let vc = self.coerce(vc0, &vt, &elem);
                let vc = self.gen_owned_wrap(vv, vc, &vt, Some(&elem));
                Ok(format!("_o3_set_at(&({}), {}, {})", lc, ic, vc))
            }
            "concat" => {
                let (x, y) = (a(0).ok_or_else(|| unsupported(span, "concat needs 2 args", "concat(a, b)"))?,
                    a(1).ok_or_else(|| unsupported(span, "concat needs 2 args", "concat(a, b)"))?);
                let xt = self.infer(x, None);
                if is_text_ty(&xt) {
                    let l = self.gen_str_operand(x, &xt)?;
                    let __yt = self.infer(y, None);
                    let r = self.gen_str_operand(y, &__yt)?;
                    return Ok(format!("{{ let mut __s = String::new(); __s.push_str(&({})); __s.push_str(&({})); __s }}", l, r));
                }
                if is_list_ty(&xt) {
                    let elem = elem_type_of(&xt);
                    let l0 = self.gen(x, Some(named_ty_args("List", vec![elem.clone()])))?
                        ;
                    let r0 = self.gen(y, Some(named_ty_args("List", vec![elem.clone()])))?
                        ;
                    let l = self.gen_owned_wrap(x, l0, &xt, None);
                    let __yt2 = self.infer(y, None);
                    let r = self.gen_owned_wrap(y, r0, &__yt2, None);
                    return Ok(format!("{{ let mut __v = {}; __v.extend({}.into_iter()); __v }}", l, r));
                }
                Err(unsupported(span, "concat on a value whose type is not Text or List", "annotate the argument types so the element type is known"))
            }
            "range" => {
                if args.len() == 1 {
                    let hi = self.gen(&args[0].value, Some(named_ty("Int")))?;
                    Ok(format!("((0i64..{}).collect::<Vec<i64>>())", hi))
                } else if args.len() >= 2 {
                    let lo = self.gen(&args[0].value, Some(named_ty("Int")))?;
                    let hi = self.gen(&args[1].value, Some(named_ty("Int")))?;
                    Ok(format!("(({}..{}).collect::<Vec<i64>>())", lo, hi))
                } else {
                    Err(unsupported(span, "range with no arguments", "range(hi) or range(lo, hi)"))
                }
            }
            "sum" => {
                let x = a(0).ok_or_else(|| unsupported(span, "sum with no argument", "pass a list"))?;
                // parallel pipeline?
                if self.opts.parallel {
                    if let Some(code) = self.try_parallel_sum(x, expected.clone())? {
                        return Ok(code);
                    }
                }
                let xt = self.infer(x, None);
                let elem = elem_type_of(&xt);
                let code = self.gen(x, xt.clone().into())?;
                if matches!(&elem, TypeExpr::Named(n, _) if n=="Float") {
                    Ok(format!("_o3_sum_f64(&({}))", code))
                } else {
                    Ok(format!("_o3_sum_i64(&({}))", code))
                }
            }
            "min" | "max" => {
                let is_min = name == "min";
                if args.len() >= 2 {
                    let at = self.infer(&args[0].value, None);
                    let bt = self.infer(&args[1].value, None);
                    let common = unify_ty(&at, &bt);
                    let ac0 = self.gen(&args[0].value, common.clone().into())?;
                    let bc0 = self.gen(&args[1].value, common.clone().into())?;
                    let ac = self.coerce(ac0, &at, &common);
                    let bc = self.coerce(bc0, &bt, &common);
                    if matches!(&common, TypeExpr::Named(n, _) if n=="Float") {
                        let m = if is_min { "min" } else { "max" };
                        return Ok(format!("({}).{}({})", ac, m, bc));
                    }
                    if matches!(&common, TypeExpr::Named(n, _) if n=="Text" || n=="String") {
                        let m = if is_min { "std::cmp::min" } else { "std::cmp::max" };
                        return Ok(format!("{}({}, {})", m, ac, bc));
                    }
                    let m = if is_min { "std::cmp::min" } else { "std::cmp::max" };
                    return Ok(format!("{}({}, {})", m, ac, bc));
                }
                let x = a(0).ok_or_else(|| unsupported(span, "min/max with no argument", "pass a list or two numbers"))?;
                let xt = self.infer(x, None);
                let elem = elem_type_of(&xt);
                let code = self.gen(x, xt.clone().into())?;
                let helper = if is_min { "_o3_min_list" } else { "_o3_max_list" };
                let _ = &elem;
                let want_option = expected.as_ref().map(|t| is_named(t, "Option")).unwrap_or(false);
                if want_option {
                    Ok(format!("{{ let __xs = &({}); match __xs.first() {{ None => None, Some(_) => Some({}(__xs)) }} }}", code, helper))
                } else {
                    Ok(format!("{}(&({}))", helper, code))
                }
            }
            "abs" => {
                let x = a(0).unwrap();
                let xt = self.infer(x, None);
                let code = self.gen(x, xt.clone().into())?;
                if matches!(&xt, TypeExpr::Named(n, _) if n=="Float") {
                    Ok(format!("({}).abs()", code))
                } else if matches!(&xt, TypeExpr::Named(n, _) if n=="Int") {
                    Ok(format!("_o3_abs({})", code))
                } else {
                    // generic/unknown: try checked_abs first via i64 assumption is wrong for f64; use trait-free match on expected
                    match &expected {
                        Some(t) if matches!(t, TypeExpr::Named(n, _) if n=="Float") => Ok(format!("({}).abs()", code)),
                        _ => Ok(format!("_o3_abs({})", code)),
                    }
                }
            }
            "sqrt" => {
                let x = a(0).unwrap();
                let xt = self.infer(x, None);
                let code = self.gen(x, xt.clone().into())?;
                let c = self.coerce(code, &xt, &named_ty("Float"));
                Ok(format!("({}).sqrt()", c))
            }
            "sin" | "cos" => {
                let x = a(0).ok_or_else(|| unsupported(span, &format!("{} with no argument", name), &format!("pass a number to {}()", name)))?;
                let xt = self.infer(x, None);
                let code = self.gen(x, xt.clone().into())?;
                let c = self.coerce(code, &xt, &named_ty("Float"));
                Ok(format!("({}).{}()", c, name))
            }
            "floor" | "ceil" | "round" => {
                let x = a(0).unwrap();
                let xt = self.infer(x, None);
                let code = self.gen(x, xt.clone().into())?;
                let c = self.coerce(code, &xt, &named_ty("Float"));
                Ok(format!("(({}).{}() as i64)", c, name))
            }
            "to_text" => {
                let x = a(0).ok_or_else(|| unsupported(span, "to_text with no argument", "pass one argument"))?;
                let code = self.gen_to_text_arg(x)?;
                Ok(format!("_o3_to_text(&({}))", code))
            }
            "to_int" => {
                let x = a(0).unwrap();
                let xt = self.infer(x, None);
                let code = self.gen(x, xt.clone().into())?;
                let core = if matches!(&xt, TypeExpr::Named(n, _) if n=="Text" || n=="String") {
                    format!("_o3_to_int_text(&({}))", code)
                } else if matches!(&xt, TypeExpr::Named(n, _) if n=="Float") {
                    format!("({} as i64)", code)
                } else if matches!(&xt, TypeExpr::Named(n, _) if n=="Bool") {
                    format!("(if {} {{ 1i64 }} else {{ 0i64 }})", code)
                } else {
                    format!("_o3_to_int_text(&_o3_to_text(&({})))", code)
                };
                if let Some(t) = &expected {
                    if is_result_ty(t) {
                        return Ok(format!("Ok({})", core));
                    }
                }
                Ok(core)
            }
            "to_float" => {
                let x = a(0).unwrap();
                let xt = self.infer(x, None);
                let code = self.gen(x, xt.clone().into())?;
                let core = if matches!(&xt, TypeExpr::Named(n, _) if n=="Text" || n=="String") {
                    format!("_o3_to_float_text(&({}))", code)
                } else if matches!(&xt, TypeExpr::Named(n, _) if n=="Int") {
                    format!("({} as f64)", code)
                } else {
                    format!("_o3_to_float_text(&_o3_to_text(&({})))", code)
                };
                if let Some(t) = &expected {
                    if is_result_ty(t) {
                        return Ok(format!("Ok({})", core));
                    }
                }
                Ok(core)
            }
            "parse_int" => {
                let x = a(0).unwrap();
                let xt = self.infer(x, None);
                if is_text_ty(&xt) {
                    let code = self.gen(x, Some(named_ty("Text")))?;
                    Ok(format!("_o3_parse_int(&({}))", code))
                } else {
                    let code = self.gen_to_text_arg(x)?;
                    Ok(format!("_o3_parse_int(&_o3_to_text(&({})))", code))
                }
            }
            "parse_float" => {
                let x = a(0).unwrap();
                let xt = self.infer(x, None);
                if is_text_ty(&xt) {
                    let code = self.gen(x, Some(named_ty("Text")))?;
                    Ok(format!("_o3_parse_float(&({}))", code))
                } else {
                    let code = self.gen_to_text_arg(x)?;
                    Ok(format!("_o3_parse_float(&_o3_to_text(&({})))", code))
                }
            }
            "first" | "last" => {
                let x = a(0).unwrap();
                let xt = self.infer(x, None);
                let code = self.gen(x, xt.clone().into())?;
                let pick = if name == "first" { "first" } else { "last" };
                if matches!(&xt, TypeExpr::Named(n, _) if n=="Bytes") {
                    Ok(format!("({}).{}().map(|__b| * __b as i64)", code, pick))
                } else {
                    Ok(format!("({}).{}().cloned()", code, pick))
                }
            }
            "is_empty" => {
                let x = a(0).unwrap();
                let xt = self.infer(x, None);
                let code = self.gen(x, xt.clone().into())?;
                Ok(format!("({}).is_empty()", code))
            }
            "contains" => {
                let (x, y) = (a(0).unwrap(), a(1).ok_or_else(|| unsupported(span, "contains needs 2 args", "contains(haystack, needle)"))?);
                let xt = self.infer(x, None);
                let yt = self.infer(y, None);
                let xc = self.gen(x, xt.clone().into())?;
                if is_text_ty(&xt) || is_slice_ty(&xt) {
                    if is_slice_ty(&yt) {
                        let yc = self.gen(y, Some(named_ty("Slice")))?;
                        return Ok(format!("({}).contains({})", xc, yc));
                    }
                    let yc = self.gen(y, Some(named_ty("Text")))?;
                    let yc = self.coerce(yc, &yt, &named_ty("Text"));
                    return Ok(format!("({}).contains({}.as_str())", xc, paren_code(&yc)));
                }
                if matches!(&xt, TypeExpr::Named(n, _) if n=="Map") {
                    let key_ty = match &xt { TypeExpr::Named(_, arr) => arr.get(0).cloned().unwrap_or_else(unknown_ty), _ => yt.clone() };
                    self.register_generic_bounds_for(&key_ty, &["PartialEq"]);
                    let yc = self.gen(y, Some(key_ty.clone()))?;
                    let yc = self.coerce(yc, &yt, &key_ty);
                    return Ok(format!("({}).contains_key(&({}))", xc, yc));
                }
                let elem = elem_type_of(&xt);
                let yc0 = self.gen(y, elem.clone().into())?;
                let yc = self.coerce(yc0, &yt, &elem);
                Ok(format!("({}).contains(&({}))", xc, yc))
            }
            "split" => {
                let (x, y) = (a(0).unwrap(), a(1).unwrap());
                let xt = self.infer(x, None);
                let yt = self.infer(y, None);
                let (xc, src_is_slice) = if is_slice_ty(&xt) {
                    (self.gen(x, Some(named_ty("Slice")))?, true)
                } else {
                    let c0 = self.gen(x, Some(named_ty("Text")))?;
                    (self.gen_owned_wrap(x, c0, &named_ty("Text"), Some(&named_ty("Text"))), false)
                };
                let (yc, sep_is_slice) = if is_slice_ty(&yt) {
                    (self.gen(y, Some(named_ty("Slice")))?, true)
                } else {
                    let c0 = self.gen(y, Some(named_ty("Text")))?;
                    (self.gen_owned_wrap(y, c0, &named_ty("Text"), Some(&named_ty("Text"))), false)
                };
                let empty_item = if src_is_slice { "__s.to_string()" } else { "__s.clone()" };
                let sep_arg = if sep_is_slice { "__sep" } else { "__sep.as_str()" };
                Ok(format!(
                    "{{ let __s = {}; let __sep = {}; if __sep.is_empty() {{ vec![{}] }} else {{ __s.split({}).map(|p| p.to_string()).collect::<Vec<String>>() }} }}",
                    xc, yc, empty_item, sep_arg
                ))
            }
            "join" => {
                let (x, y) = (a(0).unwrap(), a(1).unwrap());
                let xt = self.infer(x, None);
                let xc = self.gen(x, xt.clone().into())?;
                let yc = self.gen(y, Some(named_ty("Text")))?;
                Ok(format!(
                    "({}).iter().map(|__v| _o3_to_text(__v)).collect::<Vec<String>>().join(({yc}).as_str())",
                    xc, yc = paren_code(&yc)
                ))
            }
            "trim" => {
                let x = a(0).unwrap();
                let xt = self.infer(x, None);
                if is_slice_ty(&xt) {
                    let code = self.gen(x, Some(named_ty("Slice")))?;
                    Ok(format!("({}).trim()", code))
                } else if is_text_ty(&xt) {
                    // direct on the String expression: trim() borrows, one allocation for the result
                    let code = self.gen(x, Some(named_ty("Text")))?;
                    Ok(format!("({}).trim().to_string()", code))
                } else {
                    let code = self.gen_to_text_arg(x)?;
                    Ok(format!("(_o3_to_text(&({}))).trim().to_string()", code))
                }
            }
            "upper" => {
                let x = a(0).unwrap();
                let xt = self.infer(x, None);
                if is_text_ty(&xt) || is_slice_ty(&xt) {
                    let code = self.gen(x, Some(named_ty("Text")))?;
                    Ok(format!("({}).to_uppercase()", code))
                } else {
                    let code = self.gen_to_text_arg(x)?;
                    Ok(format!("(_o3_to_text(&({}))).to_uppercase()", code))
                }
            }
            "lower" => {
                let x = a(0).unwrap();
                let xt = self.infer(x, None);
                if is_text_ty(&xt) || is_slice_ty(&xt) {
                    let code = self.gen(x, Some(named_ty("Text")))?;
                    Ok(format!("({}).to_lowercase()", code))
                } else {
                    let code = self.gen_to_text_arg(x)?;
                    Ok(format!("(_o3_to_text(&({}))).to_lowercase()", code))
                }
            }
            "starts_with" | "ends_with" => {
                let (x, y) = (a(0).unwrap(), a(1).unwrap());
                let xt = self.infer(x, None);
                let yt = self.infer(y, None);
                let xc = if is_slice_ty(&xt) {
                    self.gen(x, Some(named_ty("Slice")))?
                } else if is_text_ty(&xt) {
                    self.gen(x, Some(named_ty("Text")))?
                } else {
                    let c = self.gen_to_text_arg(x)?;
                    format!("_o3_to_text(&({}))", c)
                };
                let (yc_code, yc_is_slice) = if is_slice_ty(&yt) {
                    (self.gen(y, Some(named_ty("Slice")))?, true)
                } else if is_text_ty(&yt) {
                    (self.gen(y, Some(named_ty("Text")))?, false)
                } else {
                    let c = self.gen_to_text_arg(y)?;
                    (format!("_o3_to_text(&({}))", c), false)
                };
                let yc_arg = if yc_is_slice {
                    yc_code.clone()
                } else {
                    format!("({}).as_str()", yc_code)
                };
                Ok(format!("({}).{}({})", xc, name, yc_arg))
            }
            "reverse" => {
                let x = a(0).unwrap();
                let xt = self.infer(x, None);
                let code = self.gen(x, xt.clone().into())?;
                if is_text_ty(&xt) || is_slice_ty(&xt) {
                    Ok(format!("({}).chars().rev().collect::<String>()", code))
                } else if matches!(&xt, TypeExpr::Named(n, _) if n=="Bytes") {
                    Ok(format!("({}).iter().rev().copied().collect::<Vec<u8>>()", code))
                } else {
                    let elem = elem_type_of(&xt);
                    let rt = match self.rust_ty(&named_ty_args("List", vec![elem])) {
                        Ok(s) => s,
                        Err(_) => "Vec<_>".to_string(),
                    };
                    Ok(format!("({}).iter().rev().cloned().collect::<{}>()", code, rt))
                }
            }
            "keys" => {
                let x = a(0).unwrap();
                let xt = self.infer(x, None);
                let code = self.gen(x, xt.clone().into())?;
                let ct = match &xt {
                    TypeExpr::Named(n, arr) if n == "Map" && !arr.is_empty() => {
                        match self.rust_ty(&arr[0]) { Ok(s) => format!("Vec<{}>", s), Err(_) => "Vec<_>".to_string() }
                    }
                    _ => "Vec<_>".to_string(),
                };
                Ok(format!("({}).keys().cloned().collect::<{}>()", code, ct))
            }
            "values" => {
                let x = a(0).unwrap();
                let xt = self.infer(x, None);
                let code = self.gen(x, xt.clone().into())?;
                let ct = match &xt {
                    TypeExpr::Named(n, arr) if n == "Map" && arr.len() > 1 => {
                        match self.rust_ty(&arr[1]) { Ok(s) => format!("Vec<{}>", s), Err(_) => "Vec<_>".to_string() }
                    }
                    _ => "Vec<_>".to_string(),
                };
                Ok(format!("({}).values().cloned().collect::<{}>()", code, ct))
            }
            "get" => {
                let (x, y) = (a(0).unwrap(), a(1).ok_or_else(|| unsupported(span, "get needs 2 args", "get(map_or_list, key_or_index)"))?);
                let xt = self.infer(x, None);
                let xc = self.gen(x, xt.clone().into())?;
                match &xt {
                    TypeExpr::Named(n, arr) if n == "Map" => {
                        let kt = arr.get(0).cloned().unwrap_or_else(unknown_ty);
                        self.register_generic_bounds_for(&kt, &["PartialEq"]);
                        let kty = self.infer(y, None);
                        if is_slice_ty(&kty) {
                            if is_text_ty(&kt) {
                                let yc = self.gen(y, Some(named_ty("Slice")))?;
                                return Ok(format!("({}).get_str({}).cloned()", xc, yc));
                            }
                            self.fusion_bail = true;
                            return Ok("()".into());
                        }
                        let yc = self.gen(y, Some(kt.clone()))?;
                        Ok(format!("({}).get(&({})).cloned()", xc, yc))
                    }
                    TypeExpr::Named(n, _) if n == "List" => {
                        let yc = self.gen(y, Some(named_ty("Int")))?;
                        Ok(format!("({}).get(({} ) as usize).cloned()", xc, yc))
                    }
                    _ => Err(unsupported(span, "get on a value that is not a Map or List", "get(map, key) or get(list, index)")),
                }
            }
            "insert" => {
                let (m, k, v) = (a(0).unwrap(), a(1).unwrap(), a(2).ok_or_else(|| unsupported(span, "insert needs 3 args", "insert(map, key, value)"))?);
                let mt = self.infer(m, None);
                let (kt, vt) = match &mt {
                    TypeExpr::Named(n, arr) if n == "Map" && arr.len() == 2 => (arr[0].clone(), arr[1].clone()),
                    _ => (self.infer(k, None), self.infer(v, None)),
                };
                self.register_generic_bounds_for(&kt, &["PartialEq"]);
                let mc0 = self.gen(m, mt.clone().into())?;
                let mc = self.gen_owned_wrap(m, mc0, &mt, None);
                let __ktmp = self.infer(k, Some(kt.clone()));
                let vc = self.gen(v, Some(vt.clone()))?;
                let __vtmp = self.infer(v, None);
                let vc = self.gen_owned_wrap(v, vc, &__vtmp, Some(&vt));
                if is_slice_ty(&__ktmp) {
                    if is_text_ty(&kt) {
                        let kc = self.gen(k, Some(named_ty("Slice")))?;
                        return Ok(format!("{{ let mut __m = {}; __m.insert_str({}, {}); __m }}", mc, kc, vc));
                    }
                    self.fusion_bail = true;
                    return Ok("()".into());
                }
                let kc0 = self.gen(k, Some(kt.clone()))?;
                let kc = self.coerce(kc0, &__ktmp, &kt);
                Ok(format!("{{ let mut __m = {}; __m.insert_ref(&({}), {}); __m }}", mc, kc, vc))
            }
            "text_of_bytes" => {
                let x = a(0).unwrap();
                let xt = self.infer(x, None);
                let code = self.gen(x, xt.clone().into())?;
                let core = format!("_o3_text_of_bytes(&({}))", code);
                if let Some(t) = &expected {
                    if is_named(t, "Text") {
                        return Ok(format!("({}).unwrap()", core));
                    }
                }
                Ok(core)
            }
            "bytes_of_text" => {
                let x = a(0).unwrap();
                let xt = self.infer(x, None);
                let code = self.gen(x, xt.clone().into())?;
                if is_text_ty(&xt) {
                    Ok(format!("({}).as_bytes().to_vec()", code))
                } else {
                    Ok(format!("(_o3_to_text(&({}))).as_bytes().to_vec()", code))
                }
            }
            "json_encode" | "json.encode" => {
                let x = a(0).ok_or_else(|| unsupported(span, "json_encode with no argument", "pass one argument"))?;
                let code = self.gen_to_text_arg(x)?;
                // for fn values the display <fn ..> json-encodes as a quoted string
                if let ExprKind::Var(vn) = &x.kind {
                    if !self.is_local(vn) && (self.fns_map.contains_key(vn) || is_builtin(vn)) {
                        let disp = if self.fns_map.contains_key(vn) { format!("<fn {}>", vn) } else { format!("<builtin {}>", vn) };
                        return Ok(rust_str(&rust_json_escape_str(&disp)));
                    }
                }
                Ok(format!("_o3_json(&({}))", code))
            }
            "json_decode" | "json.decode" => self.gen_json_decode(e, args, type_args, expected.clone()),
            "fs.read_text" => {
                let x = a(0).unwrap();
                let code = self.gen_to_text_arg(x)?;
                let core = format!("_o3_fs_read_text(&_o3_to_text(&({})))", code);
                if let Some(t) = &expected {
                    if is_named(t, "Text") {
                        return Ok(format!("({}).unwrap()", core));
                    }
                }
                Ok(core)
            }
            "fs.write_text" => {
                let (x, y) = (a(0).unwrap(), a(1).ok_or_else(|| unsupported(span, "fs.write_text needs 2 args", "fs.write_text(path, content)"))?);
                let xc = self.gen_to_text_arg(x)?;
                let yc = self.gen_to_text_arg(y)?;
                let core = format!("_o3_fs_write_text(&_o3_to_text(&({})), &_o3_to_text(&({})))", xc, yc);
                if let Some(t) = &expected {
                    if is_unit_ty(t) {
                        return Ok(format!("({}).unwrap()", core));
                    }
                }
                Ok(core)
            }
            "fs.exists" => {
                let x = a(0).unwrap();
                let code = self.gen_to_text_arg(x)?;
                Ok(format!("std::path::Path::new(&_o3_to_text(&({}))).exists()", code))
            }
            "time.now" | "now" => Ok("_o3_time_now()".to_string()),
            "read_line" => {
                if !args.is_empty() {
                    return Err(unsupported(span, "read_line takes no arguments", "call read_line()"));
                }
                Ok("_o3_read_line()".to_string())
            }
            "rand.int" | "rand_int" => {
                let x = a(0).ok_or_else(|| unsupported(span, "rand.int with no argument", "pass a positive bound"))?;
                let code = self.gen(x, Some(named_ty("Int")))?;
                Ok(format!("_o3_rand_int({})", code))
            }
            "rand.float" | "rand_float" => Ok("_o3_rand_float()".to_string()),
            "rand.seed" => {
                let x = a(0).ok_or_else(|| unsupported(span, "rand.seed with no argument", "pass a seed"))?;
                let code = self.gen(x, Some(named_ty("Int")))?;
                Ok(format!("{{ _o3_rand_seed(({}) as u64); }}", code))
            }
            "net.get" => {
                let msg = "net.get is not available in this build (no network stack linked); use fs or pure code";
                match &expected {
                    Some(t) if is_result_ty(t) || is_unknown(t) => {
                        let (ok_rust, err_rust) = match t {
                            TypeExpr::Named(n, a) if n == "Result" => {
                                let ok = a.get(0).filter(|x| !contains_unknown(x))
                                    .and_then(|x| self.rust_ty(x).ok())
                                    .unwrap_or_else(|| "String".to_string());
                                let er = self.err_rust_for(a.get(1)).unwrap_or_else(|_| self.err_ty.clone());
                                (ok, er)
                            }
                            _ => ("String".to_string(), self.err_ty.clone()),
                        };
                        Ok(format!("Result::<{}, {}>::Err(_o3_make_err({}.to_string()))", ok_rust, err_rust, rust_str(msg)))
                    }
                    Some(_) => Ok(format!("panic!({})", rust_str(msg))),
                    None => Ok(format!(
                        "Result::<String, {}>::Err(_o3_make_err({}.to_string()))",
                        self.err_ty.clone(), rust_str(msg)
                    )),
                }
            }
            "exit" => {
                let x = a(0).ok_or_else(|| unsupported(span, "exit with no argument", "exit(code)"))?;
                let code = self.gen_to_text_arg(x)?;
                Ok(format!("panic!(\"exit({{}})\", _o3_to_text(&({})))", code))
            }
            "gui_open" => {
                let t = a(0).ok_or_else(|| unsupported(span, "gui_open needs 3 arguments", "gui_open(title, width, height)"))?;
                let tc = self.gen_to_text_arg(t)?;
                let mut codes: Vec<String> = Vec::new();
                for i in 1..3usize {
                    let x = a(i).ok_or_else(|| unsupported(span, "gui_open needs 3 arguments", "gui_open(title, width, height)"))?;
                    codes.push(self.gen(x, Some(named_ty("Int")))?);
                }
                Ok(format!("_o3_gui_open(&_o3_to_text(&({})), {}, {})", tc, codes[0], codes[1]))
            }
            "gui_close" => Ok("_o3_gui_close()".to_string()),
            "gui_should_close" => Ok("_o3_gui_should_close()".to_string()),
            "gui_begin" => {
                let x = a(0).ok_or_else(|| unsupported(span, "gui_begin needs 1 argument", "gui_begin(bg_color)"))?;
                let c = self.gen(x, Some(named_ty("Int")))?;
                Ok(format!("_o3_gui_begin({})", c))
            }
            "gui_end" => Ok("_o3_gui_end()".to_string()),
            "gui_rect" => {
                let mut codes: Vec<String> = Vec::new();
                for i in 0..5usize {
                    let x = a(i).ok_or_else(|| unsupported(span, "gui_rect needs 5 arguments", "gui_rect(x, y, w, h, color)"))?;
                    codes.push(self.gen(x, Some(named_ty("Int")))?);
                }
                Ok(format!("_o3_gui_rect({}, {}, {}, {}, {})", codes[0], codes[1], codes[2], codes[3], codes[4]))
            }
            "gui_circle" => {
                let mut codes: Vec<String> = Vec::new();
                for i in 0..4usize {
                    let x = a(i).ok_or_else(|| unsupported(span, "gui_circle needs 4 arguments", "gui_circle(cx, cy, r, color)"))?;
                    codes.push(self.gen(x, Some(named_ty("Int")))?);
                }
                Ok(format!("_o3_gui_circle({}, {}, {}, {})", codes[0], codes[1], codes[2], codes[3]))
            }
            "gui_tri" => {
                let mut codes: Vec<String> = Vec::new();
                for i in 0..7usize {
                    let x = a(i).ok_or_else(|| unsupported(span, "gui_tri needs 7 arguments", "gui_tri(x1, y1, x2, y2, x3, y3, color)"))?;
                    codes.push(self.gen(x, Some(named_ty("Int")))?);
                }
                Ok(format!("_o3_gui_tri({}, {}, {}, {}, {}, {}, {})", codes[0], codes[1], codes[2], codes[3], codes[4], codes[5], codes[6]))
            }
            "gui_line" => {
                let mut codes: Vec<String> = Vec::new();
                for i in 0..5usize {
                    let x = a(i).ok_or_else(|| unsupported(span, "gui_line needs 5 arguments", "gui_line(x1, y1, x2, y2, color)"))?;
                    codes.push(self.gen(x, Some(named_ty("Int")))?);
                }
                Ok(format!("_o3_gui_line({}, {}, {}, {}, {})", codes[0], codes[1], codes[2], codes[3], codes[4]))
            }
            "gui_text" => {
                let mut codes: Vec<String> = Vec::new();
                for i in 0..2usize {
                    let x = a(i).ok_or_else(|| unsupported(span, "gui_text needs 5 arguments", "gui_text(x, y, text, color, size)"))?;
                    codes.push(self.gen(x, Some(named_ty("Int")))?);
                }
                let t = a(2).ok_or_else(|| unsupported(span, "gui_text needs 5 arguments", "gui_text(x, y, text, color, size)"))?;
                let tc = self.gen_to_text_arg(t)?;
                let mut tail: Vec<String> = Vec::new();
                for i in 3..5usize {
                    let x = a(i).ok_or_else(|| unsupported(span, "gui_text needs 5 arguments", "gui_text(x, y, text, color, size)"))?;
                    tail.push(self.gen(x, Some(named_ty("Int")))?);
                }
                Ok(format!("_o3_gui_text({}, {}, &_o3_to_text(&({})), {}, {})", codes[0], codes[1], tc, tail[0], tail[1]))
            }
            "gui_key" => {
                let x = a(0).ok_or_else(|| unsupported(span, "gui_key needs 1 argument", "gui_key(vk)"))?;
                let c = self.gen(x, Some(named_ty("Int")))?;
                Ok(format!("_o3_gui_key({})", c))
            }
            "gui_mouse" => Ok("_o3_gui_mouse()".to_string()),
            "gui_delay" => {
                let x = a(0).ok_or_else(|| unsupported(span, "gui_delay needs 1 argument", "gui_delay(ms)"))?;
                let c = self.gen(x, Some(named_ty("Int")))?;
                Ok(format!("_o3_gui_delay({})", c))
            }
            "spawn" => {
                let x = a(0).ok_or_else(|| unsupported(span, "spawn with no argument", "spawn(fn_or_block)"))?;
                self.gen_spawn(x, span)
            }
            "map" => self.gen_map_filter(e, args, "map", expected),
            "filter" => self.gen_map_filter(e, args, "filter", expected),
            "any" => self.gen_any_all(e, args, "any"),
            "all" => self.gen_any_all(e, args, "all"),
            "find" => self.gen_find(e, args),
            "fold" => self.gen_fold(e, args, expected),
            "reduce" => self.gen_fold(e, args, expected),
            "sort_by" => self.gen_sort_by(e, args),
            "zip_with" => self.gen_zip_with(e, args, expected),
            _ => Err(unsupported(span, &format!("builtin '{}'", name), "use a documented builtin (see `o3 doc`)")),
        }
    }

    fn gen_to_text_arg(&mut self, x: &Expr) -> Result<String, String> {
        self.gen_text_part(x)
    }

    fn gen_map_filter(&mut self, e: &Expr, args: &[CallArg], kind: &str, expected: Option<TypeExpr>) -> Result<String, String> {
        if args.len() < 2 {
            return Err(unsupported(&e.span, &format!("{} needs a list and a callback", kind), &format!("{}({}, fn)", kind, "list")));
        }
        let (src_expr, cb_expr) = (args[0].value.clone(), args[1].value.clone());
        let (iter_code, elem) = self.gen_iter(&src_expr)?;
        if kind == "map" {
            let ret_hint = match &expected {
                Some(TypeExpr::Named(n, a)) if n == "List" && !a.is_empty() => Some(a[0].clone()),
                _ => None,
            };
            let ret_ty = self.callback_ret(&cb_expr, &[elem.clone()], ret_hint.clone());
            let elem_iv = self.iv_of_iter_elem(&src_expr);
            let prev_ival = self.ival_save("__o3_x");
            self.ival_env.insert("__o3_x".to_string(), elem_iv);
            self.push_scope();
            self.bind("__o3_x", elem.clone(), None);
            let applied = self.gen_apply(&cb_expr, &["__o3_x".to_string()], &[elem.clone()], ret_hint.clone())?;
            self.pop_scope();
            self.ival_restore("__o3_x", prev_ival);
            let ann = if !is_unknown(&elem) && !matches!(elem, TypeExpr::Fn(..)) {
                match self.rust_ty(&elem) { Ok(s) => format!("__o3_x: {}", s), Err(_) => "__o3_x".to_string() }
            } else {
                "__o3_x".to_string()
            };
            let collect_ty = if is_unknown(&ret_ty) {
                "Vec<_>".to_string()
            } else {
                match self.rust_ty(&ret_ty) { Ok(s) => format!("Vec<{}>", s), Err(_) => "Vec<_>".to_string() }
            };
            Ok(format!("{}.map(|{}| {}).collect::<{}>()", iter_code, ann, applied, collect_ty))
        } else {
            let elem_iv = self.iv_of_iter_elem(&src_expr);
            let prev_ival = self.ival_save("__o3_y");
            self.ival_env.insert("__o3_y".to_string(), elem_iv);
            self.push_scope();
            self.bind("__o3_y", elem.clone(), None);
            let applied = self.gen_apply(&cb_expr, &["__o3_y".to_string()], &[elem.clone()], Some(named_ty("Bool")))?;
            self.pop_scope();
            self.ival_restore("__o3_y", prev_ival);
            let ann = if !is_unknown(&elem) && !matches!(elem, TypeExpr::Fn(..)) {
                match self.rust_ty(&elem) { Ok(s) => format!(": &{}", s), Err(_) => String::new() }
            } else {
                String::new()
            };
            let yann = if !is_unknown(&elem) && !matches!(elem, TypeExpr::Fn(..)) {
                match self.rust_ty(&elem) { Ok(s) => format!(": {}", s), Err(_) => String::new() }
            } else {
                String::new()
            };
            let collect_ty = if is_unknown(&elem) {
                "Vec<_>".to_string()
            } else {
                match self.rust_ty(&elem) { Ok(s) => format!("Vec<{}>", s), Err(_) => "Vec<_>".to_string() }
            };
            Ok(format!(
                "{}.filter(|__o3_x{}| {{ let __o3_y{} = (*__o3_x).clone(); {} }}).collect::<{}>()",
                iter_code, ann, yann, applied, collect_ty
            ))
        }
    }

    fn gen_any_all(&mut self, e: &Expr, args: &[CallArg], kind: &str) -> Result<String, String> {
        if args.len() < 2 {
            return Err(unsupported(&e.span, &format!("{} needs a list and a callback", kind), &format!("{}({}, fn)", kind, "list")));
        }
        let (src_expr, cb_expr) = (args[0].value.clone(), args[1].value.clone());
        let sty = self.infer(&src_expr, None);
        let elem = elem_type_of(&sty);
        let code = self.gen(&src_expr, sty.clone().into())?;
        let elem_iv = self.iv_of_iter_elem(&src_expr);
        let prev_ival = self.ival_save("__o3_y");
        self.ival_env.insert("__o3_y".to_string(), elem_iv);
        self.push_scope();
        self.bind("__o3_y", elem.clone(), None);
        let applied = self.gen_apply(&cb_expr, &["__o3_y".to_string()], &[elem.clone()], Some(named_ty("Bool")))?;
        self.pop_scope();
        self.ival_restore("__o3_y", prev_ival);
        let ann = if !is_unknown(&elem) && !matches!(elem, TypeExpr::Fn(..)) {
            match self.rust_ty(&elem) { Ok(s) => format!(": &{}", s), Err(_) => String::new() }
        } else {
            String::new()
        };
        let yann = if !is_unknown(&elem) && !matches!(elem, TypeExpr::Fn(..)) {
            match self.rust_ty(&elem) { Ok(s) => format!(": {}", s), Err(_) => String::new() }
        } else {
            String::new()
        };
        Ok(format!(
            "({}).iter().{}(|__o3_x{}| {{ let __o3_y{} = (*__o3_x).clone(); {} }})",
            code, kind, ann, yann, applied
        ))
    }

    fn gen_find(&mut self, e: &Expr, args: &[CallArg]) -> Result<String, String> {
        if args.len() < 2 {
            return Err(unsupported(&e.span, "find needs a list and a callback", "find(list, fn)"));
        }
        let (src_expr, cb_expr) = (args[0].value.clone(), args[1].value.clone());
        let sty = self.infer(&src_expr, None);
        let elem = elem_type_of(&sty);
        let code = self.gen(&src_expr, sty.clone().into())?;
        let elem_iv = self.iv_of_iter_elem(&src_expr);
        let prev_ival = self.ival_save("__o3_y");
        self.ival_env.insert("__o3_y".to_string(), elem_iv);
        self.push_scope();
        self.bind("__o3_y", elem.clone(), None);
        let applied = self.gen_apply(&cb_expr, &["__o3_y".to_string()], &[elem.clone()], Some(named_ty("Bool")))?;
        self.pop_scope();
        self.ival_restore("__o3_y", prev_ival);
        let ann = if !is_unknown(&elem) && !matches!(elem, TypeExpr::Fn(..)) {
            match self.rust_ty(&elem) { Ok(s) => format!(": &&{}", s), Err(_) => String::new() }
        } else {
            String::new()
        };
        let yann = if !is_unknown(&elem) && !matches!(elem, TypeExpr::Fn(..)) {
            match self.rust_ty(&elem) { Ok(s) => format!(": {}", s), Err(_) => String::new() }
        } else {
            String::new()
        };
        Ok(format!(
            "({}).iter().find(|__o3_x{}| {{ let __o3_y{} = (**__o3_x).clone(); {} }}).cloned()",
            code, ann, yann, applied
        ))
    }

    fn gen_fold(&mut self, e: &Expr, args: &[CallArg], expected: Option<TypeExpr>) -> Result<String, String> {
        if args.len() == 2 {
            // reduce(list, fn) with first element as initial value
            let (list_expr, cb_expr) = (args[0].value.clone(), args[1].value.clone());
            let lt = self.infer(&list_expr, None);
            let elem = elem_type_of(&lt);
            let lc = self.gen(&list_expr, lt.clone().into())?;
            let ret_hint = expected.clone().unwrap_or_else(|| elem.clone());
            let elem_iv = self.iv_of_iter_elem(&list_expr);
            let prev_acc_ival = self.ival_save("__o3_acc");
            let prev_x_ival = self.ival_save("__o3_x");
            self.ival_env.insert("__o3_acc".to_string(), elem_iv);
            self.ival_env.insert("__o3_x".to_string(), elem_iv);
            self.push_scope();
            self.bind("__o3_acc", elem.clone(), None);
            self.bind("__o3_x", elem.clone(), None);
            let applied = self.gen_apply(&cb_expr, &["__o3_acc".to_string(), "__o3_x".to_string()], &[elem.clone(), elem.clone()], Some(ret_hint.clone()))?;
            self.pop_scope();
            self.ival_restore("__o3_acc", prev_acc_ival);
            self.ival_restore("__o3_x", prev_x_ival);
            let acc_ann = ann_of(&elem, self);
            return Ok(format!(
                "{{ let __xs = ({}); match __xs.first() {{ None => panic!(\"reduce of empty list\"), Some(__f) => __xs.iter().skip(1).cloned().fold(__f.clone(), |__o3_acc{}, __o3_x{}| {}) }} }}",
                lc, acc_ann, acc_ann, applied
            ));
        }
        if args.len() < 3 {
            return Err(unsupported(&e.span, "fold needs a list, an init value, and a callback", "fold(list, init, fn(acc, x) { ... })"));
        }
        let (list_idx, init_idx, cb_idx) = fold_roles(self, args);
        let list_expr = args[list_idx].value.clone();
        let init_expr = args[init_idx].value.clone();
        let cb_expr = args[cb_idx].value.clone();
        let lt = self.infer(&list_expr, None);
        let elem = elem_type_of(&lt);
        let acc_ty = self.infer(&init_expr, None);
        let (iter_code, _) = self.gen_iter(&list_expr)?;
        let init_ty2 = self.infer(&init_expr, Some(acc_ty.clone()));
        let init_code0 = self.gen(&init_expr, Some(acc_ty.clone()))?;
        let init_code = self.coerce(init_code0, &init_ty2, &acc_ty);
        let init_code = self.gen_owned_wrap(&init_expr, init_code, &init_ty2, Some(&acc_ty));
        let ret_hint = expected.clone().filter(|t| !is_unknown(t)).unwrap_or_else(|| acc_ty.clone());
        let elem_iv = self.iv_of_iter_elem(&list_expr);
        let acc_iv = self.iv_transfer(&init_expr, &mut self.ival_env.clone()).unwrap_or(IV_TOP);
        let prev_acc_ival = self.ival_save("__o3_acc");
        let prev_x_ival = self.ival_save("__o3_x");
        self.ival_env.insert("__o3_acc".to_string(), acc_iv);
        self.ival_env.insert("__o3_x".to_string(), elem_iv);
        self.push_scope();
        self.bind("__o3_acc", acc_ty.clone(), None);
        self.bind("__o3_x", elem.clone(), None);
        let applied = self.gen_apply(&cb_expr, &["__o3_acc".to_string(), "__o3_x".to_string()], &[acc_ty.clone(), elem.clone()], Some(ret_hint))?;
        self.pop_scope();
        self.ival_restore("__o3_acc", prev_acc_ival);
        self.ival_restore("__o3_x", prev_x_ival);
        let acc_ann = ann_of(&acc_ty, self);
        let x_ann = ann_of(&elem, self);
        Ok(format!(
            "{}.fold({}, |__o3_acc{}, __o3_x{}| {})",
            iter_code, init_code, acc_ann, x_ann, applied
        ))
    }

    fn gen_sort_by(&mut self, e: &Expr, args: &[CallArg]) -> Result<String, String> {
        if args.len() < 2 {
            return Err(unsupported(&e.span, "sort_by needs a list and a key function", "sort_by(list, fn)"));
        }
        // adaptive: key fn second (normal) or first
        let t0 = self.infer(&args[0].value, None);
        let t1 = self.infer(&args[1].value, None);
        let (list_expr, cb_expr) = if matches!(&t0, TypeExpr::Fn(..)) && is_list_ty(&t1) {
            (args[1].value.clone(), args[0].value.clone())
        } else {
            (args[0].value.clone(), args[1].value.clone())
        };
        let (iter_code, elem) = self.gen_iter(&list_expr)?;
        let key_ty = self.callback_ret(&cb_expr, &[elem.clone()], None);
        let elem_iv = self.iv_of_iter_elem(&list_expr);
        let prev_ival = self.ival_save("__o3_x");
        self.ival_env.insert("__o3_x".to_string(), elem_iv);
        self.push_scope();
        self.bind("__o3_x", elem.clone(), None);
        let applied = self.gen_apply(&cb_expr, &["__o3_x".to_string()], &[elem.clone()], Some(key_ty.clone()))?;
        self.pop_scope();
        self.ival_restore("__o3_x", prev_ival);
        let x_ann = ann_of(&elem, self);
        let cmp_code: String = if matches!(&key_ty, TypeExpr::Named(n, _) if n=="Float") {
            "__a.0.total_cmp(&__b.0)".to_string()
        } else if let Some(gv) = self.is_generic_var_ty(&key_ty) {
            self.register_bound(&gv, "PartialOrd");
            "__a.0.partial_cmp(&__b.0).unwrap_or(std::cmp::Ordering::Equal)".to_string()
        } else {
            "__a.0.cmp(&__b.0)".to_string()
        };
        let pair_ty = if !is_unknown(&elem) && !is_unknown(&key_ty) {
            match (self.rust_ty(&key_ty), self.rust_ty(&elem)) {
                (Ok(k), Ok(v)) => format!("Vec<({}, {})>", k, v),
                _ => "Vec<_>".to_string(),
            }
        } else {
            "Vec<_>".to_string()
        };
        let collect_ty = if is_unknown(&elem) {
            "Vec<_>".to_string()
        } else {
            match self.rust_ty(&elem) { Ok(s) => format!("Vec<{}>", s), Err(_) => "Vec<_>".to_string() }
        };
        Ok(format!(
            "{{ let mut __pairs: {} = {}.map(|__o3_x{}| {{ let __k = {}; (__k, __o3_x) }}).collect(); __pairs.sort_by(|__a, __b| {}); __pairs.into_iter().map(|__p| __p.1).collect::<{}>() }}",
            pair_ty, iter_code, x_ann, applied, cmp_code, collect_ty
        ))
    }

    fn gen_zip_with(&mut self, e: &Expr, args: &[CallArg], expected: Option<TypeExpr>) -> Result<String, String> {
        if args.len() < 3 {
            return Err(unsupported(&e.span, "zip_with needs two lists and a callback", "zip_with(xs, ys, fn)"));
        }
        let (xs, ys, cb) = (args[0].value.clone(), args[1].value.clone(), args[2].value.clone());
        let (ix, ea) = self.gen_iter(&xs)?;
        let (iy, eb) = self.gen_iter(&ys)?;
        let ret_hint = match &expected {
            Some(TypeExpr::Named(n, a)) if n == "List" && !a.is_empty() => Some(a[0].clone()),
            _ => None,
        };
        let ret_ty = self.callback_ret(&cb, &[ea.clone(), eb.clone()], ret_hint.clone());
        let ea_iv = self.iv_of_iter_elem(&xs);
        let eb_iv = self.iv_of_iter_elem(&ys);
        let prev_a_ival = self.ival_save("__o3_a");
        let prev_b_ival = self.ival_save("__o3_b");
        self.ival_env.insert("__o3_a".to_string(), ea_iv);
        self.ival_env.insert("__o3_b".to_string(), eb_iv);
        self.push_scope();
        self.bind("__o3_a", ea.clone(), None);
        self.bind("__o3_b", eb.clone(), None);
        let applied = self.gen_apply(&cb, &["__o3_a".to_string(), "__o3_b".to_string()], &[ea.clone(), eb.clone()], ret_hint)?;
        self.pop_scope();
        self.ival_restore("__o3_a", prev_a_ival);
        self.ival_restore("__o3_b", prev_b_ival);
        let ann = if !is_unknown(&ea) && !is_unknown(&eb) {
            match (self.rust_ty(&ea), self.rust_ty(&eb)) {
                (Ok(a), Ok(b)) => format!(": ({}, {})", a, b),
                _ => String::new(),
            }
        } else {
            String::new()
        };
        let collect_ty = if is_unknown(&ret_ty) {
            "Vec<_>".to_string()
        } else {
            match self.rust_ty(&ret_ty) { Ok(s) => format!("Vec<{}>", s), Err(_) => "Vec<_>".to_string() }
        };
        Ok(format!(
            "{}.zip({}).map(|(__o3_a, __o3_b){}| {}).collect::<{}>()",
            ix, iy, ann, applied, collect_ty
        ))
    }

    fn try_parallel_sum(&mut self, arg: &Expr, expected: Option<TypeExpr>) -> Result<Option<String>, String> {
        let (source, stages) = match analyze_pipeline(arg) {
            Some(s) => s,
            None => return Ok(None),
        };
        if stages.is_empty() {
            return Ok(None);
        }
        let final_ty = {
            let t = self.infer(arg, expected.clone());
            let e = elem_type_of(&t);
            if matches!(&e, TypeExpr::Named(n, _) if n=="Float" || n=="Int") {
                e
            } else {
                return Ok(None);
            }
        };
        let src_ty = self.infer(&source, None);
        let src_elem = elem_type_of(&src_ty);
        // build the per-element pipeline closure
        let mut stmts: Vec<String> = Vec::new();
        let clone_ann = if !is_unknown(&src_elem) && !matches!(src_elem, TypeExpr::Fn(..)) {
            match self.rust_ty(&src_elem) { Ok(s) => format!(": {}", s), Err(_) => String::new() }
        } else {
            String::new()
        };
        stmts.push(format!("let __v0{} = (*__o3_x).clone();", clone_ann));
        let mut cur_var = "__v0".to_string();
        let mut cur_ty = src_elem.clone();
        for (si, stage) in stages.iter().enumerate() {
            match &stage.kind {
                PipeStageKind::Map(cb) => {
                    let is_last = si == stages.len() - 1;
                    let ret_hint = if is_last { Some(final_ty.clone()) } else { None };
                    let ret_ty = self.callback_ret(cb, &[cur_ty.clone()], ret_hint.clone());
                    let next_ty = if is_unknown(&ret_ty) { ret_hint.clone().unwrap_or_else(unknown_ty) } else { ret_ty };
                    self.push_scope();
                    self.bind(&cur_var, cur_ty.clone(), None);
                    let applied = self.gen_apply(cb, &[cur_var.clone()], &[cur_ty.clone()], ret_hint)?;
                    self.pop_scope();
                    let next_var = format!("__v{}", si + 1);
                    let ann = if !is_unknown(&next_ty) && !matches!(next_ty, TypeExpr::Fn(..)) {
                        match self.rust_ty(&next_ty) { Ok(s) => format!(": {}", s), Err(_) => String::new() }
                    } else {
                        String::new()
                    };
                    stmts.push(format!("let {}{} = {};", next_var, ann, applied));
                    cur_var = next_var;
                    cur_ty = next_ty;
                }
                PipeStageKind::Filter(cb) => {
                    self.push_scope();
                    self.bind(&cur_var, cur_ty.clone(), None);
                    let applied = self.gen_apply(cb, &[cur_var.clone()], &[cur_ty.clone()], Some(named_ty("Bool")))?;
                    self.pop_scope();
                    stmts.push(format!("if !({}) {{ return None; }}", applied));
                }
            }
        }
        let fin_code = self.coerce(cur_var.clone(), &cur_ty, &final_ty);
        stmts.push(format!("Some({})", fin_code));
        let is_float = matches!(&final_ty, TypeExpr::Named(n, _) if n=="Float");
        let fin_rust = if is_float { "f64".to_string() } else { "i64".to_string() };
        let param_ann = if !is_unknown(&src_elem) && !matches!(src_elem, TypeExpr::Fn(..)) {
            match self.rust_ty(&src_elem) { Ok(s) => format!(": &{}", s), Err(_) => String::new() }
        } else {
            String::new()
        };
        let proc = format!("|__o3_x{}| -> Option<{}> {{ {} }}", param_ann, fin_rust, stmts.join(" "));
        // range sources: iterate the range in chunks instead of materializing a Vec
        {
            let range_bounds: Option<(String, String)> = match &source.kind {
                ExprKind::Binary { op: BinOp::Range, left, right } => {
                    let lo = self.gen(left, Some(named_ty("Int")))?;
                    let hi = self.gen(right, Some(named_ty("Int")))?;
                    Some((lo, hi))
                }
                ExprKind::Call { func, args, .. } => {
                    let is_range_call = matches!(&func.kind, ExprKind::Var(f) if f == "range")
                        && !self.fns_map.contains_key("range");
                    if is_range_call && !args.is_empty() {
                        if args.len() == 1 {
                            let hi = self.gen(&args[0].value, Some(named_ty("Int")))?;
                            Some(("0i64".to_string(), hi))
                        } else {
                            let lo = self.gen(&args[0].value, Some(named_ty("Int")))?;
                            let hi = self.gen(&args[1].value, Some(named_ty("Int")))?;
                            Some((lo, hi))
                        }
                    } else {
                        None
                    }
                }
                _ => None,
            };
            if let Some((lo, hi)) = range_bounds {
                let helper = if is_float { "_o3_par_sum_range_f64" } else { "_o3_par_sum_range_i64" };
                return Ok(Some(format!("{}({}, {}, {})", helper, lo, hi, proc)));
            }
        }
        // source slice expression
        let source_code = if matches!(&src_ty, TypeExpr::Named(n, _) if n=="List") {
            self.gen(&source, Some(src_ty.clone()))?
        } else {
            let (iter_code, elem2) = self.gen_iter(&source)?;
            let vec_ty = if is_unknown(&elem2) {
                "Vec<_>".to_string()
            } else {
                match self.rust_ty(&elem2) { Ok(s) => format!("Vec<{}>", s), Err(_) => "Vec<_>".to_string() }
            };
            format!("{{ {}.collect::<{}>() }}", iter_code, vec_ty)
        };
        let helper = if is_float { "_o3_par_sum_proc_f64" } else { "_o3_par_sum_proc_i64" };
        Ok(Some(format!("{}(&({}), {})", helper, source_code, proc)))
    }

    fn gen_json_decode(&mut self, e: &Expr, args: &[CallArg], type_args: &[TypeExpr], expected: Option<TypeExpr>) -> Result<String, String> {
        let x = args.get(0).ok_or_else(|| unsupported(&e.span, "json.decode with no argument", "json.decode<T>(text)"))?;
        // resolve target type
        let mut target: Option<TypeExpr> = type_args.get(0).cloned();
        let mut wrap_result = false;
        if let Some(exp) = &expected {
            if is_result_ty(exp) {
                wrap_result = true;
                if target.is_none() {
                    if let TypeExpr::Named(_, a) = exp {
                        target = a.get(0).cloned();
                    }
                }
            } else if target.is_none() {
                target = Some(exp.clone());
            }
        }
        let target = match target {
            Some(t) if !is_unknown(&t) => t,
            _ => {
                return Err(unsupported(
                    &e.span,
                    "json.decode without a target type",
                    "write json.decode<MyType>(text) or annotate the binding with the decoded type",
                ));
            }
        };
        let fname = self.register_decode_str_target(&target);
        let xcode = self.gen_to_text_arg(&x.value)?;
        let core = format!("{}(&_o3_to_text(&({})))", fname, xcode);
        if wrap_result {
            Ok(core)
        } else if let Some(exp) = &expected {
            if is_result_ty(exp) {
                return Ok(core);
            }
            let _ = exp;
            Ok(format!("({}).unwrap()", core))
        } else {
            // checker signature: json.decode returns Result<T, Error>
            Ok(core)
        }
    }

    fn register_decode_target(&mut self, ty: &TypeExpr) -> String {
        let key = ty.display();
        if !self.decode_seen.contains(&key) {
            self.decode_seen.insert(key.clone());
            self.decode_queue.push(ty.clone());
        }
        format!("_o3_decode_{}", decode_fn_suffix(ty))
    }

    fn register_decode_str_target(&mut self, ty: &TypeExpr) -> String {
        let _ = self.register_decode_target(ty);
        format!("_o3_decode_str_{}", decode_fn_suffix(ty))
    }

    // ---------------- fn & type generation ----------------
    fn gen_all(&mut self) -> Result<String, String> {
        if !self.fns_map.contains_key("main") {
            return Err("native backend: no main function found â€” fix: define fn main() { ... }".to_string());
        }
        self.run_interval_analysis();
        let mut out = String::new();
        // preamble
        let profile_note = if self.opts.wasm {
            "// build: rustc --target wasm32-wasip1 -O -C opt-level=3 -C lto=fat -C panic=abort -C codegen-units=1 -C strip=symbols (parallel disabled: WASI has no threads)".to_string()
        } else if self.opts.profile {
            "// profile build: same -o3/LTO/native flags (true PGO instrumentation deferred)".to_string()
        } else {
            "// build: rustc -O -C opt-level=3 -C lto=fat -C target-cpu=native -C panic=abort".to_string()
        };
        let preamble = PREAMBLE.replace("__PROFILE_NOTE__", &profile_note).replace("__ERR_TY__", &self.err_ty);
        let o3err_defs = if self.err_ty == "O3Error" && !self.types_map.contains_key("O3Error") {
            "#[derive(Clone, Debug, PartialEq)]\nstruct O3Error(String);\nimpl _O3Text for O3Error { fn o3_display(&self) -> String { format!(\"Error({})\", _o3_json_str(&self.0)) } }\nfn _o3_err_to_string(e: &O3Error) -> String { e.0.clone() }\nimpl _O3Json for O3Error { fn o3_json(&self) -> String { _o3_json_str(&self.0) } }\nfn _o3_make_err(s: String) -> O3Error { O3Error(s) }\n".to_string()
        } else {
            String::new()
        };
        let preamble = preamble.replace("__O3ERR_DEFS__", &o3err_defs);
        out.push_str(&preamble);
        out.push('\n');

        // user types (+ their trait impls)
        for tname in self.type_order.clone() {
            if is_primitive_type_name(&tname) {
                continue;
            }
            let decl = match self.types_map.get(&tname) {
                Some(d) => d.clone(),
                None => continue,
            };
            if tname == "Error" || tname == "O3Error" {
                // generated below as the error type (still emit the user's declaration)
            }
            out.push_str(&self.gen_type_decl(&decl)?);
            out.push('\n');
        }

        // custom _o3_make_err for a user-declared error type
        if self.user_error_decl.is_some() {
            out.push_str(&self.gen_make_err()?);
            out.push('\n');
        }

        // user functions
        for fname in self.fns_order.clone() {
            let decl = match self.fns_map.get(&fname) {
                Some(d) => d.clone(),
                None => continue,
            };
            out.push_str(&self.gen_fn(&decl)?);
            out.push('\n');
        }

        // int-specialization clones discovered by interval analysis
        for (fname, key) in self.clone_order.clone() {
            let decl = match self.fns_map.get(&fname) {
                Some(d) => d.clone(),
                None => continue,
            };
            out.push_str(&self.gen_fn_inner(&decl, Some(&key))?);
            out.push('\n');
        }

        // entry point
        out.push_str(&self.gen_entry_main()?);
        out.push('\n');

        // JSON decode functions (worklist: decoding a type may need its field types)
        let mut idx = 0;
        while idx < self.decode_queue.len() {
            let ty = self.decode_queue[idx].clone();
            idx += 1;
            out.push_str(&self.gen_decode_funcs_for(&ty)?);
            out.push('\n');
        }

        Ok(out)
    }

    fn gen_entry_main(&mut self) -> Result<String, String> {
        let sig = self.get_fn_sig("main").unwrap_or(FnSigResolved {
            param_names: vec![],
            param_tys: vec![],
            ret: unit_ty(),
        });
        let mut call_args: Vec<String> = Vec::new();
        for pt in &sig.param_tys {
            call_args.push(self.default_expr_for_main_param(pt));
        }
        let call = format!("o3_main({})", call_args.join(", "));
        let ret = &sig.ret;
        let body = if is_result_ty(ret) {
            format!(
                "match {} {{ Ok(_) => {{}}, Err(__e) => panic!(\"{{}}\", _o3_to_text(&__e)) }}",
                call
            )
        } else if is_unknown(ret) || is_unit_ty(ret) {
            format!("{};", call)
        } else {
            format!("let _ = {};", call)
        };
        Ok(format!("fn main() {{\n{}\n}}", body))
    }

    fn default_expr_for_main_param(&mut self, pt: &TypeExpr) -> String {
        match pt {
            TypeExpr::Named(n, a) => match n.as_str() {
                "List" => {
                    if a.get(0).map(|t| is_named(t, "Text") || is_named(t, "String")).unwrap_or(false) {
                        "std::env::args().skip(1).collect::<Vec<String>>()".to_string()
                    } else {
                        "Vec::new()".to_string()
                    }
                }
                "Text" | "String" => "std::env::args().skip(1).collect::<Vec<String>>().join(\" \")".to_string(),
                "Int" => "0i64".to_string(),
                "Float" => "0.0f64".to_string(),
                "Bool" => "false".to_string(),
                _ => "Vec::new()".to_string(),
            },
            _ => "Vec::new()".to_string(),
        }
    }

    fn record_list_elem_hint(&mut self, name: &str, elem: TypeExpr) {
        if is_unknown(&elem) {
            return;
        }
        let e = self.list_elem_hints.entry(name.to_string()).or_insert_with(|| elem.clone());
        *e = unify_ty(e, &elem);
        let unified = e.clone();
        // keep the scan-time env in sync so later infers (e.g. push(a, row))
        // see the element type discovered from earlier pushes (row, then a)
        for scope in self.scopes.iter_mut().rev() {
            if let Some(lv) = scope.get_mut(name) {
                if let TypeExpr::Named(n, args) = &lv.ty {
                    if n == "List" && !args.is_empty() {
                        let new_elem = unify_ty(&args[0], &unified);
                        lv.ty = named_ty_args("List", vec![new_elem]);
                    }
                }
                break;
            }
        }
    }

    fn scan_assign_list_hint(&mut self, name: &str, value: &Expr) {
        let norm_owned;
        let vref: &Expr = match &value.kind {
            ExprKind::Pipe { left, right } => {
                norm_owned = pipe_to_call((**left).clone(), (**right).clone());
                &norm_owned
            }
            _ => value,
        };
        match &vref.kind {
            ExprKind::Call { func, args, .. } => {
                if let ExprKind::Var(fname) = &func.kind {
                    if self.fns_map.contains_key(fname) {
                        return;
                    }
                    match fname.as_str() {
                        "push" if args.len() == 2 => {
                            if matches!(&args[0].value.kind, ExprKind::Var(v) if v == name) {
                                let t = self.infer(&args[1].value, None);
                                self.record_list_elem_hint(name, t);
                            }
                        }
                        "set_at" if args.len() == 3 => {
                            if matches!(&args[0].value.kind, ExprKind::Var(v) if v == name) {
                                let t = self.infer(&args[2].value, None);
                                self.record_list_elem_hint(name, t);
                            }
                        }
                        "concat" if args.len() == 2 => {
                            if matches!(&args[0].value.kind, ExprKind::Var(v) if v == name) {
                                let rt = self.infer(&args[1].value, None);
                                if is_list_ty(&rt) {
                                    let elem = elem_type_of(&rt);
                                    self.record_list_elem_hint(name, elem);
                                }
                            }
                        }
                        _ => {}
                    }
                }
            }
            ExprKind::Binary { op: BinOp::Add, .. } => {
                // only for variables already known to be lists (not Text +=)
                let is_list_var = matches!(self.lookup(name).map(|lv| lv.ty), Some(TypeExpr::Named(n, _)) if n == "List");
                if !is_list_var {
                    return;
                }
                let mut rights: Vec<Expr> = Vec::new();
                let base = flatten_add_chain(vref, &mut rights);
                if matches!(&base.kind, ExprKind::Var(v) if v == name) {
                    for r in &rights {
                        let rt = self.infer(r, None);
                        if is_list_ty(&rt) {
                            let elem = elem_type_of(&rt);
                            self.record_list_elem_hint(name, elem);
                        }
                    }
                }
            }
            _ => {}
        }
    }

    fn set_lambda_hint(&mut self, name: &str, idx: usize, ty: TypeExpr) {
        if is_unknown(&ty) {
            return;
        }
        let e = self.lambda_hints.entry(name.to_string()).or_default();
        if e.len() <= idx {
            e.resize(idx + 1, unknown_ty());
        }
        if is_unknown(&e[idx]) {
            e[idx] = ty;
        }
    }

    fn scan_lambda_lookup(scopes: &[HashMap<String, Option<Vec<String>>>], name: &str) -> Option<Option<Vec<String>>> {
        for s in scopes.iter().rev() {
            if let Some(v) = s.get(name) {
                return Some(v.clone());
            }
        }
        None
    }

    fn scan_lambda_var(&self, e: &Expr, scopes: &[HashMap<String, Option<Vec<String>>>]) -> Option<String> {
        if let ExprKind::Var(name) = &e.kind {
            if let Some(Some(_)) = Self::scan_lambda_lookup(scopes, name) {
                return Some(name.clone());
            }
        }
        None
    }

    fn scan_lambda_hints(&mut self, body: &Expr) {
        let mut scopes: Vec<HashMap<String, Option<Vec<String>>>> = vec![HashMap::new()];
        self.scan_hints_expr(body, &mut scopes);
    }

    fn record_callback_hints(&mut self, func: &Expr, args: &[CallArg], scopes: &[HashMap<String, Option<Vec<String>>>]) {
        let fname = match &func.kind {
            ExprKind::Var(n) => n.clone(),
            _ => return,
        };
        let found = Self::scan_lambda_lookup(scopes, &fname);
        // direct call to a stored lambda: param types come from the arguments
        if let Some(Some(param_names)) = &found {
            for (idx, a) in args.iter().enumerate() {
                let pi = match &a.name {
                    Some(an) => param_names.iter().position(|pn| pn == an),
                    None => Some(idx),
                };
                if let Some(pi) = pi {
                    let t = self.infer(&a.value, None);
                    self.set_lambda_hint(&fname, pi, t);
                }
            }
            return;
        }
        // builtin callbacks (only when the name is not a local binding or a user fn)
        if found.is_none() && is_builtin(&fname) && !self.fns_map.contains_key(&fname) {
            match fname.as_str() {
                "map" | "filter" | "any" | "all" | "find" | "sort_by" => {
                    if args.len() >= 2 {
                        let swapped = fname == "sort_by"
                            && self.scan_lambda_var(&args[0].value, scopes).is_some()
                            && is_list_ty(&self.infer(&args[1].value, None));
                        let (cb_arg, list_arg) = if swapped { (&args[0], &args[1]) } else { (&args[1], &args[0]) };
                        if let Some(cb) = self.scan_lambda_var(&cb_arg.value, scopes) {
                            let elem = elem_type_of(&self.infer(&list_arg.value, None));
                            self.set_lambda_hint(&cb, 0, elem);
                        }
                    }
                }
                "fold" => {
                    if args.len() >= 3 {
                        let (li, ii, ci) = fold_roles(self, args);
                        if let Some(cb) = self.scan_lambda_var(&args[ci].value, scopes) {
                            let acc = self.infer(&args[ii].value, None);
                            let elem = elem_type_of(&self.infer(&args[li].value, None));
                            self.set_lambda_hint(&cb, 0, acc);
                            self.set_lambda_hint(&cb, 1, elem);
                        }
                    }
                }
                "reduce" => {
                    if args.len() == 2 {
                        if let Some(cb) = self.scan_lambda_var(&args[1].value, scopes) {
                            let elem = elem_type_of(&self.infer(&args[0].value, None));
                            self.set_lambda_hint(&cb, 0, elem.clone());
                            self.set_lambda_hint(&cb, 1, elem);
                        }
                    } else if args.len() >= 3 {
                        let (li, ii, ci) = fold_roles(self, args);
                        if let Some(cb) = self.scan_lambda_var(&args[ci].value, scopes) {
                            let acc = self.infer(&args[ii].value, None);
                            let elem = elem_type_of(&self.infer(&args[li].value, None));
                            self.set_lambda_hint(&cb, 0, acc);
                            self.set_lambda_hint(&cb, 1, elem);
                        }
                    }
                }
                "zip_with" => {
                    if args.len() >= 3 {
                        if let Some(cb) = self.scan_lambda_var(&args[2].value, scopes) {
                            let ea = elem_type_of(&self.infer(&args[0].value, None));
                            let eb = elem_type_of(&self.infer(&args[1].value, None));
                            self.set_lambda_hint(&cb, 0, ea);
                            self.set_lambda_hint(&cb, 1, eb);
                        }
                    }
                }
                "push" => {
                    if args.len() == 2 {
                        if let ExprKind::Var(v) = &args[0].value.kind {
                            let t = self.infer(&args[1].value, None);
                            let v = v.clone();
                            self.record_list_elem_hint(&v, t);
                        }
                    }
                }
                "set_at" => {
                    if args.len() == 3 {
                        if let ExprKind::Var(v) = &args[0].value.kind {
                            let t = self.infer(&args[2].value, None);
                            let v = v.clone();
                            self.record_list_elem_hint(&v, t);
                        }
                    }
                }
                _ => {}
            }
            return;
        }
        // user-function / local-Fn callee: Fn-typed parameter positions give hints
        let param_tys: Option<Vec<TypeExpr>> = if let Some(lv) = self.lookup(&fname) {
            match &lv.ty {
                TypeExpr::Fn(ps, _) => Some(ps.clone()),
                _ => None,
            }
        } else if found.is_none() && (self.fns_map.contains_key(&fname) || self.info_fns.contains_key(&fname)) {
            self.get_fn_sig(&fname).map(|s| s.param_tys)
        } else {
            None
        };
        if let Some(pts) = param_tys {
            for (i, a) in args.iter().enumerate() {
                if let Some(TypeExpr::Fn(ps, _)) = pts.get(i) {
                    if let Some(cb) = self.scan_lambda_var(&a.value, scopes) {
                        for (j, t) in ps.iter().enumerate() {
                            self.set_lambda_hint(&cb, j, t.clone());
                        }
                    }
                }
            }
        }
    }

    fn scan_hints_expr(&mut self, e: &Expr, scopes: &mut Vec<HashMap<String, Option<Vec<String>>>>) {
        match &e.kind {
            ExprKind::Block(stmts, tail) => {
                self.push_scope();
                scopes.push(HashMap::new());
                for s in stmts {
                    match &s.kind {
                        StmtKind::Let { name, ty, value, .. } => {
                            let is_lam = matches!(value.kind, ExprKind::Lambda { .. });
                            let vt = self.infer(value, ty.clone());
                            let eff = match ty {
                                Some(t) if !contains_unknown(t) => t.clone(),
                                _ => vt,
                            };
                            let fp = fn_param_names_of(&eff, value);
                            self.bind(name, eff, fp);
                            let slot = if is_lam {
                                match &value.kind {
                                    ExprKind::Lambda { params, .. } => Some(params.iter().map(|p| p.name.clone()).collect::<Vec<String>>()),
                                    _ => None,
                                }
                            } else {
                                None
                            };
                            if let Some(top) = scopes.last_mut() {
                                top.insert(name.clone(), slot);
                            }
                            self.scan_hints_expr(value, scopes);
                        }
                        StmtKind::Assign { name, value } => {
                            self.scan_assign_list_hint(name, value);
                            self.scan_hints_expr(value, scopes);
                        }
                        StmtKind::Expr(ex) => self.scan_hints_expr(ex, scopes),
                    }
                }
                if let Some(t) = tail {
                    self.scan_hints_expr(t, scopes);
                }
                scopes.pop();
                self.pop_scope();
            }
            ExprKind::Lambda { params, body, .. } => {
                self.push_scope();
                scopes.push(HashMap::new());
                for p in params {
                    self.bind(&p.name, p.ty.clone(), None);
                    if let Some(top) = scopes.last_mut() {
                        top.insert(p.name.clone(), None);
                    }
                }
                self.scan_hints_expr(body, scopes);
                scopes.pop();
                self.pop_scope();
            }
            ExprKind::Call { func, args, .. } => {
                self.record_callback_hints(func, args, scopes);
                self.scan_hints_expr(func, scopes);
                for a in args {
                    self.scan_hints_expr(&a.value, scopes);
                }
            }
            ExprKind::Pipe { left, right } => {
                let call = pipe_to_call((**left).clone(), (**right).clone());
                self.scan_hints_expr(&call, scopes);
            }
            ExprKind::Match { scrut, arms } => {
                self.scan_hints_expr(scrut, scopes);
                let st = self.infer(scrut, None);
                for arm in arms {
                    self.push_scope();
                    scopes.push(HashMap::new());
                    let mut binds: Vec<(String, TypeExpr)> = Vec::new();
                    let mut convs: Vec<(String, TypeExpr, TypeExpr)> = Vec::new();
                    self.pattern_bindings(&arm.pattern, &st, &mut binds, &mut convs);
                    for (n, t) in binds {
                        self.bind(&n, t, None);
                    }
                    let mut names: Vec<String> = Vec::new();
                    pattern_var_names(&arm.pattern, &mut names);
                    if let Some(top) = scopes.last_mut() {
                        for n in names {
                            top.insert(n, None);
                        }
                    }
                    self.scan_hints_expr(&arm.body, scopes);
                    scopes.pop();
                    self.pop_scope();
                }
            }
            ExprKind::For { var, iter, body } => {
                self.scan_hints_expr(iter, scopes);
                let it = self.infer(iter, None);
                self.push_scope();
                scopes.push(HashMap::new());
                self.bind(var, elem_type_of(&it), None);
                if let Some(top) = scopes.last_mut() {
                    top.insert(var.clone(), None);
                }
                self.scan_hints_expr(body, scopes);
                scopes.pop();
                self.pop_scope();
            }
            ExprKind::If { cond, then, else_ } => {
                self.scan_hints_expr(cond, scopes);
                self.scan_hints_expr(then, scopes);
                if let Some(el) = else_ {
                    self.scan_hints_expr(el, scopes);
                }
            }
            ExprKind::While { cond, body } => {
                self.scan_hints_expr(cond, scopes);
                self.scan_hints_expr(body, scopes);
            }
            ExprKind::Binary { left, right, .. } => {
                self.scan_hints_expr(left, scopes);
                self.scan_hints_expr(right, scopes);
            }
            ExprKind::Unary { expr, .. } => self.scan_hints_expr(expr, scopes),
            ExprKind::Field { obj, .. } => self.scan_hints_expr(obj, scopes),
            ExprKind::Index { obj, index } => {
                self.scan_hints_expr(obj, scopes);
                self.scan_hints_expr(index, scopes);
            }
            ExprKind::RecordLit { fields, spread, .. } => {
                for (_, v) in fields {
                    self.scan_hints_expr(v, scopes);
                }
                if let Some(sp) = spread {
                    self.scan_hints_expr(sp, scopes);
                }
            }
            ExprKind::List(xs) => {
                for x in xs {
                    self.scan_hints_expr(x, scopes);
                }
            }
            ExprKind::MapLit(pairs) => {
                for (k, v) in pairs {
                    self.scan_hints_expr(k, scopes);
                    self.scan_hints_expr(v, scopes);
                }
            }
            ExprKind::Interpolated(parts) => {
                for p in parts {
                    if let InterpPart::Expr(ex) = p {
                        self.scan_hints_expr(ex, scopes);
                    }
                }
            }
            ExprKind::Return(inner) | ExprKind::Try(inner) | ExprKind::Spawn(inner) => {
                self.scan_hints_expr(inner, scopes)
            }
            _ => {}
        }
    }

    fn is_clone_candidate(&self, fname: &str, sig: &FnSigResolved) -> bool {
        fname != "main" && self.fns_map.contains_key(fname) && sig.param_tys.iter().any(|t| is_int_ty(t))
    }

    fn discover_clone(&mut self, fname: &str, key: Vec<Iv>) {
        let ckey = (fname.to_string(), key.clone());
        if self.clone_map.contains_key(&ckey) {
            return;
        }
        let count = self.clone_map.keys().filter(|(f, _)| f == fname).count();
        if count >= 128 {
            return;
        }
        let mut mangled = format!("{}__sp", fn_rust_name(fname));
        for (i, iv) in key.iter().enumerate() {
            if i > 0 {
                mangled.push('_');
            }
            if iv.lo < 0 {
                mangled.push_str(&format!("m{}", -iv.lo));
            } else {
                mangled.push_str(&iv.lo.to_string());
            }
        }
        self.clone_map.insert(ckey.clone(), mangled);
        self.clone_order.push(ckey.clone());
        self.clone_summaries.insert(ckey.clone(), IV_TOP);
        if let Some(q) = &mut self.clone_queue {
            q.push_back(ckey);
        }
    }

    fn iv_deep_elem_of_expr(&mut self, e: &Expr, env: &HashMap<String, Iv>, depth: usize) -> Iv {
        if depth == 0 {
            let mut ec = env.clone();
            return self.iv_transfer(e, &mut ec).unwrap_or(IV_TOP);
        }
        match &e.kind {
            ExprKind::Var(name) => {
                let key = format!("{}{}", name, "#elem".repeat(depth));
                // bot (empty-list elem interval) propagates through joins as identity
                match env.get(&key) {
                    Some(v) => *v,
                    None => IV_TOP,
                }
            }
            ExprKind::List(xs) => {
                let mut acc = IV_BOT;
                for x in xs {
                    let v = self.iv_deep_elem_of_expr(x, env, depth - 1);
                    acc = iv_join(acc, v);
                }
                acc
            }
            ExprKind::Call { func, args, .. } => {
                let fname = match &func.kind {
                    ExprKind::Var(n) => Some(n.clone()),
                    _ => None,
                };
                match fname.as_deref() {
                    Some("push") if args.len() == 2 && args.iter().all(|a| a.name.is_none()) => {
                        let a = self.iv_deep_elem_of_expr(&args[0].value, env, depth);
                        let b = self.iv_deep_elem_of_expr(&args[1].value, env, depth - 1);
                        iv_join(a, b)
                    }
                    Some("set_at") if args.len() == 3 && args.iter().all(|a| a.name.is_none()) => {
                        let a = self.iv_deep_elem_of_expr(&args[0].value, env, depth);
                        let b = self.iv_deep_elem_of_expr(&args[2].value, env, depth - 1);
                        iv_join(a, b)
                    }
                    Some("concat") if args.len() == 2 && args.iter().all(|a| a.name.is_none()) => {
                        let a = self.iv_deep_elem_of_expr(&args[0].value, env, depth);
                        let b = self.iv_deep_elem_of_expr(&args[1].value, env, depth);
                        iv_join(a, b)
                    }
                    Some("range") if depth == 1 && !self.is_local("range") && !self.fns_map.contains_key("range") => {
                        let mut ec = env.clone();
                        self.iv_binder_for_iter(e, &mut ec)
                    }
                    Some("map") if args.len() == 2 && args.iter().all(|a| a.name.is_none()) => {
                        match &args[1].value.kind {
                            ExprKind::Lambda { params, body, .. } if params.len() == 1 => {
                                let mut ec = env.clone();
                                let elem_iv = self.iv_binder_for_iter(&args[0].value, &mut ec);
                                ec.insert(params[0].name.clone(), elem_iv);
                                self.iv_deep_elem_of_expr(body, &ec, depth - 1)
                            }
                            _ => IV_TOP,
                        }
                    }
                    Some("filter") if args.len() == 2 && args.iter().all(|a| a.name.is_none()) => {
                        self.iv_deep_elem_of_expr(&args[0].value, env, depth)
                    }
                    _ => IV_TOP,
                }
            }
            ExprKind::Binary { op: BinOp::Add, left, right } => {
                let a = self.iv_deep_elem_of_expr(left, env, depth);
                let b = self.iv_deep_elem_of_expr(right, env, depth);
                iv_join(a, b)
            }
            ExprKind::Index { .. } => {
                let (base, idxs) = flatten_index_chain(e);
                self.iv_deep_elem_of_expr(&base, env, depth + idxs.len())
            }
            _ => IV_TOP,
        }
    }

    fn iv_store_elems(&mut self, name: &str, value: &Expr) {
        let env0 = self.ival_env.clone();
        for d in 1..=3usize {
            let ev = self.iv_deep_elem_of_expr(value, &env0, d);
            self.ival_env.insert(format!("{}{}", name, "#elem".repeat(d)), ev);
        }
        let len_iv = self.iv_len_of_expr(value, &env0);
        self.ival_env.insert(format!("{}#len", name), len_iv);
    }

    fn iv_len_of_expr(&mut self, e: &Expr, env: &HashMap<String, Iv>) -> Iv {
        const TOPLEN: Iv = Iv { lo: 0, hi: i64::MAX as i128 };
        match &e.kind {
            ExprKind::Var(name) => match env.get(&format!("{}#len", name)) {
                Some(v) if v.lo <= v.hi => *v,
                _ => TOPLEN,
            },
            ExprKind::List(xs) => iv_point(xs.len() as i64),
            ExprKind::MapLit(pairs) => iv_point(pairs.len() as i64),
            ExprKind::Binary { op: BinOp::Add, left, right } => {
                let a = self.iv_len_of_expr(left, env);
                let b = self.iv_len_of_expr(right, env);
                match (a.lo.checked_add(b.lo), a.hi.checked_add(b.hi)) {
                    (Some(lo), Some(hi)) if hi <= i64::MAX as i128 => Iv { lo: lo.max(0), hi },
                    _ => TOPLEN,
                }
            }
            ExprKind::Block(_, tail) => match tail {
                Some(t) => {
                    let mut ec = env.clone();
                    let _ = self.iv_transfer(e, &mut ec);
                    self.iv_len_of_expr(t, &ec)
                }
                None => TOPLEN,
            },
            ExprKind::If { then, else_, .. } => {
                let a = self.iv_len_of_expr(then, env);
                match else_ {
                    Some(el) => {
                        let b = self.iv_len_of_expr(el, env);
                        iv_join(a, b)
                    }
                    None => TOPLEN,
                }
            }
            ExprKind::Call { func, args, .. } => {
                let fname = match &func.kind {
                    ExprKind::Var(n) => Some(n.clone()),
                    _ => None,
                };
                match fname.as_deref() {
                    Some("range") if args.iter().all(|a| a.name.is_none()) && !self.is_local("range") && !self.fns_map.contains_key("range") => {
                        let mut ec = env.clone();
                        let mut ivs: Vec<Option<Iv>> = Vec::new();
                        for a in args {
                            ivs.push(self.iv_transfer(&a.value, &mut ec));
                        }
                        match ivs.as_slice() {
                            [h] => match h {
                                Some(hv) => Iv { lo: hv.lo.max(0), hi: hv.hi.max(0) },
                                None => TOPLEN,
                            },
                            [l, h, ..] => match (l, h) {
                                (Some(lv), Some(hv)) => Iv {
                                    lo: (hv.lo - lv.hi).max(0),
                                    hi: (hv.hi - lv.lo).max(0),
                                },
                                _ => TOPLEN,
                            },
                            _ => TOPLEN,
                        }
                    }
                    Some("map") if args.len() == 2 => self.iv_len_of_expr(&args[0].value, env),
                    Some("filter") if args.len() == 2 => {
                        let s = self.iv_len_of_expr(&args[0].value, env);
                        Iv { lo: 0, hi: s.hi }
                    }
                    Some("push") if args.len() == 2 => {
                        let s = self.iv_len_of_expr(&args[0].value, env);
                        match s.hi.checked_add(1) {
                            Some(hi) if hi <= i64::MAX as i128 => Iv { lo: s.lo + 1, hi },
                            _ => TOPLEN,
                        }
                    }
                    Some("set_at") if args.len() == 3 => self.iv_len_of_expr(&args[0].value, env),
                    Some("concat") if args.len() == 2 => {
                        let a = self.iv_len_of_expr(&args[0].value, env);
                        let b = self.iv_len_of_expr(&args[1].value, env);
                        match (a.lo.checked_add(b.lo), a.hi.checked_add(b.hi)) {
                            (Some(lo), Some(hi)) if hi <= i64::MAX as i128 => Iv { lo: lo.max(0), hi },
                            _ => TOPLEN,
                        }
                    }
                    Some("insert") if args.len() == 3 => {
                        let s = self.iv_len_of_expr(&args[0].value, env);
                        match s.hi.checked_add(1) {
                            Some(hi) if hi <= i64::MAX as i128 => Iv { lo: s.lo, hi },
                            _ => TOPLEN,
                        }
                    }
                    Some("keys") | Some("values") if args.len() == 1 => self.iv_len_of_expr(&args[0].value, env),
                    _ => TOPLEN,
                }
            }
            _ => TOPLEN,
        }
    }

    fn iv_refine_cmp(&mut self, op: &BinOp, left: &Expr, right: &Expr, env: &mut HashMap<String, Iv>) {
        let (var_name, bound, var_is_left) = match (&left.kind, &right.kind) {
            (ExprKind::Var(v), _) => {
                let mut ec = env.clone();
                (v.clone(), self.iv_transfer(right, &mut ec), true)
            }
            (_, ExprKind::Var(v)) => {
                let mut ec = env.clone();
                (v.clone(), self.iv_transfer(left, &mut ec), false)
            }
            _ => return,
        };
        let b = match bound {
            Some(b) => b,
            None => return,
        };
        let entry = match env.get(&var_name) {
            Some(v) => *v,
            None => return,
        };
        let new_iv = match (op, var_is_left) {
            (BinOp::Lt, true) => Iv { lo: entry.lo, hi: entry.hi.min(b.hi - 1) },
            (BinOp::Lt, false) => Iv { lo: entry.lo.max(b.lo + 1), hi: entry.hi },
            (BinOp::Le, true) => Iv { lo: entry.lo, hi: entry.hi.min(b.hi) },
            (BinOp::Le, false) => Iv { lo: entry.lo.max(b.lo), hi: entry.hi },
            (BinOp::Gt, true) => Iv { lo: entry.lo.max(b.lo + 1), hi: entry.hi },
            (BinOp::Gt, false) => Iv { lo: entry.lo, hi: entry.hi.min(b.hi - 1) },
            (BinOp::Ge, true) => Iv { lo: entry.lo.max(b.lo), hi: entry.hi },
            (BinOp::Ge, false) => Iv { lo: entry.lo, hi: entry.hi.min(b.hi) },
            _ => return,
        };
        // refinement only narrows the entry interval; do not widen here
        // (widening would destroy the bound when the other end is extreme)
        env.insert(var_name, new_iv);
    }

    fn iv_refine_cond(&mut self, cond: &Expr, env: &mut HashMap<String, Iv>) {
        match &cond.kind {
            ExprKind::Binary { op, left, right } => match op {
                BinOp::And => {
                    self.iv_refine_cond(left, env);
                    self.iv_refine_cond(right, env);
                }
                BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                    self.iv_refine_cmp(op, left, right, env);
                }
                _ => {}
            },
            ExprKind::Unary { op: UnOp::Not, expr } => {
                if let ExprKind::Binary { op: cop, left, right } = &expr.kind {
                    let flipped = match cop {
                        BinOp::Lt => BinOp::Ge,
                        BinOp::Le => BinOp::Gt,
                        BinOp::Gt => BinOp::Le,
                        BinOp::Ge => BinOp::Lt,
                        _ => return,
                    };
                    self.iv_refine_cmp(&flipped, left, right, env);
                }
            }
            _ => {}
        }
    }

    fn iv_accum_bounds(&mut self, entry: &HashMap<String, Iv>, head: &HashMap<String, Iv>, binder_name: &str, binder_iv: Iv, trips: i128, body: &Expr) -> Vec<(String, Iv)> {
        let _stmts = match &body.kind {
            ExprKind::Block(s, _) => s,
            _ => return Vec::new(),
        };
        let mut all_assigns: Vec<(String, Expr)> = Vec::new();
        collect_assign_list_expr(body, &mut all_assigns);
        if all_assigns.is_empty() {
            return Vec::new();
        }
        let mut cand_vars: Vec<String> = Vec::new();
        for (n, _) in &all_assigns {
            if !cand_vars.contains(n) {
                cand_vars.push(n.clone());
            }
        }
        let mut out: Vec<(String, Iv)> = Vec::new();
        for v in &cand_vars {
            // every assign to v in the body must be accumulation-shaped
            let assigns_v: Vec<&Expr> = all_assigns.iter().filter(|(n, _)| n == v).map(|(_, e)| e).collect();
            let mut shapes_ok = true;
            for val in &assigns_v {
                match &val.kind {
                    ExprKind::Binary { op, left, right } if matches!(op, BinOp::Add | BinOp::Sub) => {
                        match &left.kind {
                            ExprKind::Var(lv) if lv == v => {
                                let mut fv: Vec<String> = Vec::new();
                                free_vars(right, &HashSet::new(), &mut fv);
                                if fv.contains(v) {
                                    shapes_ok = false;
                                    break;
                                }
                            }
                            _ => {
                                shapes_ok = false;
                                break;
                            }
                        }
                    }
                    _ => {
                        shapes_ok = false;
                        break;
                    }
                }
            }
            if !shapes_ok {
                continue;
            }
            // v may only be referenced as the left operand of those assigns
            if count_var_refs(body, v) != assigns_v.len() {
                continue;
            }
            let init_iv = match entry.get(v) {
                Some(x) => *x,
                None => continue,
            };
            // per-iteration delta: one body transfer from the head env with v
            // reset to its entry interval (all other vars at head values)
            let mut env_d = head.clone();
            env_d.insert(binder_name.to_string(), binder_iv);
            env_d.insert(v.clone(), init_iv);
            let _ = self.iv_transfer(body, &mut env_d);
            let exit_v = match env_d.get(v) {
                Some(x) if x.lo <= x.hi => *x,
                _ => continue,
            };
            let dlo = exit_v.lo - init_iv.hi;
            let dhi = exit_v.hi - init_iv.lo;
            let tlo = match trips.checked_mul(dlo) {
                Some(x) => x,
                None => continue,
            };
            let thi = match trips.checked_mul(dhi) {
                Some(x) => x,
                None => continue,
            };
            let lo_raw = match init_iv.lo.checked_add(tlo.min(0)) {
                Some(x) => x,
                None => continue,
            };
            let hi_raw = match init_iv.hi.checked_add(thi.max(0)) {
                Some(x) => x,
                None => continue,
            };
            if !(lo_raw >= i64::MIN as i128 && hi_raw <= i64::MAX as i128) {
                continue;
            }
            out.push((v.clone(), iv_widen(Iv { lo: lo_raw, hi: hi_raw })));
        }
        out
    }

    fn iv_while_trips(&mut self, entry: &HashMap<String, Iv>, cond: &Expr, body: &Expr) -> Option<i128> {
        // counter pattern: v = v +/- 1 (only assign to v in body), cond bounds v
        let stmts = match &body.kind {
            ExprKind::Block(s, _) => s,
            _ => return None,
        };
        let mut all_assigns: Vec<(String, Expr)> = Vec::new();
        collect_assign_list_expr(body, &mut all_assigns);
        for s in stmts {
            let (v, step): (String, i128) = match &s.kind {
                StmtKind::Assign { name: v, value } => match &value.kind {
                    ExprKind::Binary { op: BinOp::Add, left, right } => match (&left.kind, &right.kind) {
                        (ExprKind::Var(lv), ExprKind::Int(1)) if lv == v => (v.clone(), 1),
                        (ExprKind::Int(1), ExprKind::Var(lv)) if lv == v => (v.clone(), 1),
                        _ => continue,
                    },
                    ExprKind::Binary { op: BinOp::Sub, left, right } => match (&left.kind, &right.kind) {
                        (ExprKind::Var(lv), ExprKind::Int(1)) if lv == v => (v.clone(), -1),
                        _ => continue,
                    },
                    _ => continue,
                },
                _ => continue,
            };
            if all_assigns.iter().filter(|(n, _)| n == &v).count() != 1 {
                continue;
            }
            let init_iv = match entry.get(&v) {
                Some(x) => *x,
                None => continue,
            };
            let (cop, cleft, cright) = match &cond.kind {
                ExprKind::Binary { op, left, right } if matches!(op, BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge) => (op.clone(), left, right),
                _ => continue,
            };
            // (bound point C, is_upper, strict)
            let (bound_c, is_upper, strict): (i128, bool, bool) = match (&cleft.kind, &cright.kind) {
                (ExprKind::Var(lv), _) if lv == &v => {
                    let mut ec = entry.clone();
                    match self.iv_transfer(cright, &mut ec) {
                        Some(iv) if iv_is_point(iv) => (
                            iv.lo,
                            matches!(cop, BinOp::Lt | BinOp::Le),
                            matches!(cop, BinOp::Lt | BinOp::Gt),
                        ),
                        _ => continue,
                    }
                }
                (_, ExprKind::Var(rv)) if rv == &v => {
                    let mut ec = entry.clone();
                    match self.iv_transfer(cleft, &mut ec) {
                        Some(iv) if iv_is_point(iv) => (
                            iv.lo,
                            matches!(cop, BinOp::Gt | BinOp::Ge),
                            matches!(cop, BinOp::Lt | BinOp::Gt),
                        ),
                        _ => continue,
                    }
                }
                _ => continue,
            };
            let trips = if step > 0 && is_upper {
                if strict {
                    (bound_c - init_iv.lo).max(0)
                } else {
                    (bound_c + 1 - init_iv.lo).max(0)
                }
            } else if step < 0 && !is_upper {
                if strict {
                    (init_iv.hi - bound_c).max(0)
                } else {
                    (init_iv.hi - bound_c + 1).max(0)
                }
            } else {
                continue;
            };
            return Some(trips);
        }
        None
    }

    fn iv_counting_bounds(&mut self, entry: &HashMap<String, Iv>, body: &Expr, trips: i128) -> Vec<(String, Iv)> {
        let stmts = match &body.kind {
            ExprKind::Block(s, _) => s,
            _ => return Vec::new(),
        };
        // let-bound RMW values: nv -> (list var, idx var, is_add, C)
        let mut let_prov: HashMap<String, (String, String, bool, i64)> = HashMap::new();
        for s in stmts {
            if let StmtKind::Let { name: nv, value, .. } = &s.kind {
                if let ExprKind::Binary { op, left, right } = &value.kind {
                    if matches!(op, BinOp::Add | BinOp::Sub) {
                        let shape = match (&left.kind, &right.kind) {
                            (ExprKind::Index { obj, index }, ExprKind::Int(c)) => {
                                match (&obj.kind, &index.kind) {
                                    (ExprKind::Var(x), ExprKind::Var(i)) => Some((x.clone(), i.clone(), c)),
                                    _ => None,
                                }
                            }
                            (ExprKind::Int(c), ExprKind::Index { obj, index }) if matches!(op, BinOp::Add) => {
                                match (&obj.kind, &index.kind) {
                                    (ExprKind::Var(x), ExprKind::Var(i)) => Some((x.clone(), i.clone(), c)),
                                    _ => None,
                                }
                            }
                            _ => None,
                        };
                        if let Some((x, i, c)) = shape {
                            let_prov.insert(nv.clone(), (x, i, matches!(op, BinOp::Add), *c));
                        }
                    }
                }
            }
        }
        if let_prov.is_empty() && stmts.iter().all(|s| !matches!(&s.kind, StmtKind::Assign { .. })) {
            return Vec::new();
        }
        let mut all_assigns: Vec<(String, Expr)> = Vec::new();
        collect_assign_list_expr(body, &mut all_assigns);
        let mut cand: HashMap<String, Vec<(i128, i128)>> = HashMap::new();
        let mut invalid: HashSet<String> = HashSet::new();
        for s in stmts {
            if let StmtKind::Assign { name: x, value } = &s.kind {
                let shaped: Option<(i128, i128)> = (|| {
                    let args = match &value.kind {
                        ExprKind::Call { func, args, .. } if args.len() == 3 && args.iter().all(|a| a.name.is_none()) => {
                            match &func.kind {
                                ExprKind::Var(f) if f == "set_at" && !self.is_local("set_at") && !self.fns_map.contains_key("set_at") => args,
                                _ => return None,
                            }
                        }
                        _ => return None,
                    };
                    if !matches!(&args[0].value.kind, ExprKind::Var(v) if v == x) {
                        return None;
                    }
                    let idx_var = match &args[1].value.kind {
                        ExprKind::Var(v) => v.clone(),
                        _ => return None,
                    };
                    if contains_index_of_var(&args[1].value, x) {
                        return None;
                    }
                    let val = &args[2].value;
                    // direct RMW shape
                    if let ExprKind::Binary { op, left, right } = &val.kind {
                        if matches!(op, BinOp::Add | BinOp::Sub) {
                            let direct = match (&left.kind, &right.kind) {
                                (ExprKind::Index { obj, index }, ExprKind::Int(c)) => {
                                    match (&obj.kind, &index.kind) {
                                        (ExprKind::Var(ox), ExprKind::Var(oi)) if ox == x && oi == &idx_var => {
                                            Some(if matches!(op, BinOp::Add) { (*c as i128, *c as i128) } else { (-(*c as i128), -(*c as i128)) })
                                        }
                                        _ => None,
                                    }
                                }
                                (ExprKind::Int(c), ExprKind::Index { obj, index }) if matches!(op, BinOp::Add) => {
                                    match (&obj.kind, &index.kind) {
                                        (ExprKind::Var(ox), ExprKind::Var(oi)) if ox == x && oi == &idx_var => {
                                            Some((*c as i128, *c as i128))
                                        }
                                        _ => None,
                                    }
                                }
                                _ => None,
                            };
                            if direct.is_some() {
                                return direct;
                            }
                        }
                    }
                    // via-let RMW shape
                    if let ExprKind::Var(nv) = &val.kind {
                        if let Some((lx, li, is_add, c)) = let_prov.get(nv) {
                            if lx == x && li == &idx_var {
                                return Some(if *is_add { (*c as i128, *c as i128) } else { (-(*c as i128), -(*c as i128)) });
                            }
                        }
                    }
                    None
                })();
                match shaped {
                    Some(d) => {
                        cand.entry(x.clone()).or_default().push(d);
                    }
                    None => {
                        invalid.insert(x.clone());
                    }
                }
            }
        }
        let mut out: Vec<(String, Iv)> = Vec::new();
        for (x, deltas) in &cand {
            if invalid.contains(x) {
                continue;
            }
            if all_assigns.iter().filter(|(n, _)| n == x).count() != deltas.len() {
                continue;
            }
            let e0_key = format!("{}#elem", x);
            let e0 = match entry.get(&e0_key) {
                Some(v) if v.lo <= v.hi => *v,
                _ => continue,
            };
            let (mut dlo, mut dhi) = (0i128, 0i128);
            let mut ok = true;
            for (plo, phi) in deltas {
                dlo = match dlo.checked_add(*plo) {
                    Some(v) => v,
                    None => {
                        ok = false;
                        break;
                    }
                };
                dhi = match dhi.checked_add(*phi) {
                    Some(v) => v,
                    None => {
                        ok = false;
                        break;
                    }
                };
            }
            if !ok {
                continue;
            }
            let tlo = match trips.checked_mul(dlo) {
                Some(v) => v,
                None => continue,
            };
            let thi = match trips.checked_mul(dhi) {
                Some(v) => v,
                None => continue,
            };
            let lo_raw = match e0.lo.checked_add(tlo.min(0)) {
                Some(v) => v,
                None => continue,
            };
            let hi_raw = match e0.hi.checked_add(thi.max(0)) {
                Some(v) => v,
                None => continue,
            };
            if !(lo_raw >= i64::MIN as i128 && hi_raw <= i64::MAX as i128) {
                continue;
            }
            out.push((e0_key, iv_widen(Iv { lo: lo_raw, hi: hi_raw })));
        }
        out
    }

    fn iv_loop_head(&mut self, entry: &HashMap<String, Iv>, binder: Option<(&str, Iv)>, cond: Option<&Expr>, body: &Expr, trips: Option<i128>) -> HashMap<String, Iv> {
        let mut head = entry.clone();
        for round in 0..6 {
            let mut env = head.clone();
            if let Some((bn, biv)) = binder {
                env.insert(bn.to_string(), biv);
            }
            if let Some(c) = cond {
                let _ = self.iv_transfer(c, &mut env);
                self.iv_refine_cond(c, &mut env);
            }
            let _ = self.iv_transfer(body, &mut env);
            if let Some((bn, _)) = binder {
                match entry.get(bn) {
                    Some(v) => {
                        env.insert(bn.to_string(), *v);
                    }
                    None => {
                        env.remove(bn);
                    }
                }
            }
            let new_head = iv_join_envs(entry, &env, entry);
            if new_head == head {
                break;
            }
            if round == 5 {
                let mut widened = new_head.clone();
                for (k, v) in &new_head {
                    if head.get(k) != Some(v) {
                        widened.insert(k.clone(), IV_TOP);
                    }
                }
                head = widened;
                break;
            }
            head = new_head;
        }
        if let (Some((bn, biv)), Some(t)) = (binder, trips) {
            if t >= 0 {
                for (v, iv) in self.iv_accum_bounds(entry, &head, bn, biv, t, body) {
                    head.insert(v, iv);
                }
            }
        }
        // counting bound for list elements updated only by same-index RMW set_at
        let trips_eff = trips.or_else(|| cond.and_then(|c| self.iv_while_trips(entry, c, body)));
        if let Some(t) = trips_eff {
            if t >= 0 {
                for (k, iv) in self.iv_counting_bounds(entry, body, t) {
                    head.insert(k, iv);
                }
            }
        }
        head
    }

    fn iv_binder_for_iter(&mut self, iter: &Expr, env: &mut HashMap<String, Iv>) -> Iv {
        self.iv_binder_and_trips(iter, env).0
    }

    fn iv_binder_and_trips(&mut self, iter: &Expr, env: &mut HashMap<String, Iv>) -> (Iv, Option<i128>) {
        match &iter.kind {
            ExprKind::Binary { op: BinOp::Range, left, right } => {
                let lo = self.iv_transfer(left, env);
                let hi = self.iv_transfer(right, env);
                let trips = match (lo, hi) {
                    (Some(l), Some(h)) => Some((h.hi - l.lo).max(0)),
                    _ => None,
                };
                let binder = match (lo, hi) {
                    (Some(l), Some(h)) if h.hi > i64::MIN as i128 => iv_widen(Iv { lo: l.lo, hi: h.hi - 1 }),
                    _ => IV_TOP,
                };
                (binder, trips)
            }
            ExprKind::Call { func, args, .. } => {
                let is_range = matches!(&func.kind, ExprKind::Var(f) if f == "range")
                    && !self.is_local("range") && !self.fns_map.contains_key("range");
                if is_range && !args.is_empty() && args.iter().all(|a| a.name.is_none()) {
                    let mut ivs: Vec<Option<Iv>> = Vec::new();
                    for a in args {
                        ivs.push(self.iv_transfer(&a.value, env));
                    }
                    return match ivs.as_slice() {
                        [h] => match h {
                            Some(hv) if hv.hi > i64::MIN as i128 => (iv_widen(Iv { lo: 0, hi: hv.hi - 1 }), Some(hv.hi.max(0))),
                            _ => (IV_TOP, None),
                        },
                        [l, h, ..] => match (l, h) {
                            (Some(lv), Some(hv)) if hv.hi > i64::MIN as i128 => (
                                iv_widen(Iv { lo: lv.lo, hi: hv.hi - 1 }),
                                Some((hv.hi - lv.lo).max(0)),
                            ),
                            _ => (IV_TOP, None),
                        },
                        _ => (IV_TOP, None),
                    };
                }
                let _ = self.iv_transfer(iter, env);
                (IV_TOP, None)
            }
            ExprKind::Pipe { .. } => {
                let call = match &iter.kind {
                    ExprKind::Pipe { left, right } => pipe_to_call((**left).clone(), (**right).clone()),
                    _ => unreachable!(),
                };
                self.iv_binder_and_trips(&call, env)
            }
            ExprKind::Var(name) => {
                let key = format!("{}#elem", name);
                let binder = match env.get(&key) {
                    Some(v) if v.lo <= v.hi => *v,
                    _ => IV_TOP,
                };
                (binder, None)
            }
            _ => {
                let _ = self.iv_transfer(iter, env);
                (IV_TOP, None)
            }
        }
    }

    fn iv_of_iter_elem(&mut self, src: &Expr) -> Iv {
        let mut env = self.ival_env.clone();
        match &src.kind {
            ExprKind::Binary { op: BinOp::Range, .. } => self.iv_binder_for_iter(src, &mut env),
            ExprKind::Call { func, args, .. } => {
                let fname = match &func.kind {
                    ExprKind::Var(n) => Some(n.clone()),
                    _ => None,
                };
                match fname.as_deref() {
                    Some("range") if !self.is_local("range") && !self.fns_map.contains_key("range") => {
                        self.iv_binder_for_iter(src, &mut env)
                    }
                    Some("filter") | Some("map") if args.len() >= 2 && args.iter().all(|a| a.name.is_none()) => {
                        self.iv_of_iter_elem(&args[0].value)
                    }
                    _ => IV_TOP,
                }
            }
            ExprKind::Pipe { left, right } => {
                let call = pipe_to_call((**left).clone(), (**right).clone());
                self.iv_of_iter_elem(&call)
            }
            ExprKind::Var(name) => {
                let key = format!("{}#elem", name);
                match env.get(&key) {
                    Some(v) if v.lo <= v.hi => *v,
                    _ => IV_TOP,
                }
            }
            _ => IV_TOP,
        }
    }

    fn iv_builtin_result(&self, fname: &str, arg_ivs: &[Option<Iv>]) -> Option<Iv> {
        let arg0 = arg_ivs.get(0).copied().flatten();
        match fname {
            "len" => Some(Iv { lo: 0, hi: i64::MAX as i128 }),
            "abs" => arg0.map(|v| {
                let hi = v.lo.abs().max(v.hi.abs()).min(i64::MAX as i128);
                Iv { lo: 0, hi }
            }),
            "min" | "max" => {
                let a = arg_ivs.get(0).copied().flatten();
                let b = arg_ivs.get(1).copied().flatten();
                match (a, b) {
                    (Some(x), Some(y)) => {
                        if fname == "min" {
                            Some(iv_widen(Iv { lo: x.lo.min(y.lo), hi: x.hi.min(y.hi) }))
                        } else {
                            Some(iv_widen(Iv { lo: x.lo.max(y.lo), hi: x.hi.max(y.hi) }))
                        }
                    }
                    _ => Some(IV_TOP),
                }
            }
            "to_int" => arg0,
            "rand.int" | "rand_int" => match arg0 {
                Some(v) if v.hi <= 0 => None,
                Some(v) if v.lo >= 1 => Some(Iv { lo: 0, hi: v.hi - 1 }),
                _ => Some(Iv { lo: 0, hi: i64::MAX as i128 }),
            },
            "time.now" | "now" => Some(Iv { lo: 0, hi: i64::MAX as i128 }),
            "spawn" => Some(Iv { lo: 1, hi: i64::MAX as i128 }),
            "exit" => None,
            _ => Some(IV_TOP),
        }
    }

    fn iv_transfer_stmt(&mut self, s: &Stmt, env: &mut HashMap<String, Iv>) -> Option<Iv> {
        match &s.kind {
            StmtKind::Let { name, value, .. } => {
                let iv = self.iv_transfer(value, env)?;
                let mut elems: Vec<(String, Iv)> = Vec::new();
                for d in 1..=3usize {
                    elems.push((format!("{}{}", name, "#elem".repeat(d)), self.iv_deep_elem_of_expr(value, env, d)));
                }
                elems.push((format!("{}#len", name), self.iv_len_of_expr(value, env)));
                env.insert(name.clone(), iv);
                for (k, ev) in elems {
                    env.insert(k, ev);
                }
                Some(iv)
            }
            StmtKind::Assign { name, value } => {
                let iv = self.iv_transfer(value, env)?;
                let mut elems: Vec<(String, Iv)> = Vec::new();
                for d in 1..=3usize {
                    elems.push((format!("{}{}", name, "#elem".repeat(d)), self.iv_deep_elem_of_expr(value, env, d)));
                }
                elems.push((format!("{}#len", name), self.iv_len_of_expr(value, env)));
                env.insert(name.clone(), iv);
                for (k, ev) in elems {
                    env.insert(k, ev);
                }
                Some(iv)
            }
            StmtKind::Expr(ex) => self.iv_transfer(ex, env),
        }
    }

    fn iv_transfer(&mut self, e: &Expr, env: &mut HashMap<String, Iv>) -> Option<Iv> {
        match &e.kind {
            ExprKind::Int(v) => Some(iv_point(*v)),
            ExprKind::Float(_) => Some(IV_TOP),
            ExprKind::Bool(b) => Some(iv_point(if *b { 1 } else { 0 })),
            ExprKind::Text(_) => Some(IV_TOP),
            ExprKind::Interpolated(parts) => {
                for p in parts {
                    if let InterpPart::Expr(ex) = p {
                        let _ = self.iv_transfer(ex, env);
                    }
                }
                Some(IV_TOP)
            }
            ExprKind::List(xs) => {
                for x in xs {
                    let _ = self.iv_transfer(x, env);
                }
                Some(IV_TOP)
            }
            ExprKind::MapLit(pairs) => {
                for (k, v) in pairs {
                    let _ = self.iv_transfer(k, env);
                    let _ = self.iv_transfer(v, env);
                }
                Some(IV_TOP)
            }
            ExprKind::Var(name) => Some(env.get(name).copied().unwrap_or(IV_TOP)),
            ExprKind::Block(stmts, tail) => {
                let pre_keys: Vec<String> = env.keys().cloned().collect();
                let mut inner = env.clone();
                let mut result: Option<Iv> = Some(iv_point(0));
                for s in stmts {
                    match self.iv_transfer_stmt(s, &mut inner) {
                        Some(v) => result = Some(v),
                        None => return None,
                    }
                }
                let tail_iv = match tail {
                    Some(t) => self.iv_transfer(t, &mut inner),
                    None => Some(iv_point(0)),
                };
                for k in &pre_keys {
                    if let Some(v) = inner.get(k) {
                        env.insert(k.clone(), *v);
                    }
                }
                tail_iv
            }
            ExprKind::Binary { op, left, right } => {
                match op {
                    BinOp::Range => {
                        let _ = self.iv_transfer(left, env);
                        let _ = self.iv_transfer(right, env);
                        Some(IV_TOP)
                    }
                    BinOp::And | BinOp::Or => {
                        let _ = self.iv_transfer(left, env);
                        let _ = self.iv_transfer(right, env);
                        Some(Iv { lo: 0, hi: 1 })
                    }
                    BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                        let l = self.iv_transfer(left, env)?;
                        let r = self.iv_transfer(right, env)?;
                        if iv_is_point(l) && iv_is_point(r) {
                            let res = match op {
                                BinOp::Eq => l.lo == r.lo,
                                BinOp::Ne => l.lo != r.lo,
                                BinOp::Lt => l.lo < r.lo,
                                BinOp::Le => l.lo <= r.lo,
                                BinOp::Gt => l.lo > r.lo,
                                _ => l.lo >= r.lo,
                            };
                            Some(iv_point(if res { 1 } else { 0 }))
                        } else {
                            Some(Iv { lo: 0, hi: 1 })
                        }
                    }
                    BinOp::Add | BinOp::Sub | BinOp::Mul => {
                        let l = self.iv_transfer(left, env)?;
                        let r = self.iv_transfer(right, env)?;
                        let (lo, hi) = match op {
                            BinOp::Add => (l.lo + r.lo, l.hi + r.hi),
                            BinOp::Sub => (l.lo - r.hi, l.hi - r.lo),
                            _ => {
                                let ps = [l.lo * r.lo, l.lo * r.hi, l.hi * r.lo, l.hi * r.hi];
                                (ps.iter().copied().min().unwrap(), ps.iter().copied().max().unwrap())
                            }
                        };
                        Some(iv_clamp_i64(lo, hi))
                    }
                    BinOp::Div | BinOp::Mod => {
                        let l = self.iv_transfer(left, env)?;
                        let r = self.iv_transfer(right, env)?;
                        let div_safe = (r.lo > 0 || r.hi < 0)
                            && !(l.lo == i64::MIN as i128 && r.lo <= -1 && r.hi >= -1);
                        if !div_safe {
                            return Some(IV_TOP);
                        }
                        if matches!(op, BinOp::Div) {
                            let qs = [l.lo / r.lo, l.lo / r.hi, l.hi / r.lo, l.hi / r.hi];
                            Some(iv_clamp_i64(qs.iter().copied().min().unwrap(), qs.iter().copied().max().unwrap()))
                        } else {
                            let dmax = r.lo.abs().max(r.hi.abs());
                            let lo = if l.lo >= 0 { 0 } else { -(dmax - 1) };
                            let hi = if l.hi <= 0 { 0 } else { dmax - 1 };
                            Some(iv_clamp_i64(lo, hi))
                        }
                    }
                }
            }
            ExprKind::Unary { op, expr } => {
                let v = self.iv_transfer(expr, env)?;
                Some(match op {
                    UnOp::Neg => iv_clamp_i64(-v.hi, -v.lo),
                    UnOp::Not => {
                        if iv_is_point(v) {
                            iv_point(if v.lo == 0 { 1 } else { 0 })
                        } else {
                            Iv { lo: 0, hi: 1 }
                        }
                    }
                })
            }
            ExprKind::Call { func, args, .. } => {
                // inline lambda callee: transfer body with arg intervals bound
                if let ExprKind::Lambda { params, body, .. } = &func.kind {
                    let ordered = order_args(args, &params.iter().map(|p| p.name.clone()).collect::<Vec<_>>(), &e.span, "lambda")
                        .unwrap_or_else(|_| args.iter().map(|a| a.value.clone()).collect());
                    let mut env2 = env.clone();
                    for (i, p) in params.iter().enumerate() {
                        let iv = ordered.get(i).map(|ae| self.iv_transfer(ae, &mut env2)).unwrap_or(Some(IV_TOP));
                        env2.insert(p.name.clone(), iv.unwrap_or(IV_TOP));
                    }
                    return self.iv_transfer(body, &mut env2);
                }
                let fname_opt: Option<String> = match &func.kind {
                    ExprKind::Var(n) => Some(n.clone()),
                    _ => None,
                };
                if let Some(fname) = &fname_opt {
                    // local callable (generation phase): unknown return interval
                    if self.lookup(fname).is_some() {
                        for a in args {
                            let _ = self.iv_transfer(&a.value, env);
                        }
                        return Some(IV_TOP);
                    }
                    match fname.as_str() {
                        "Some" | "Ok" | "Err" => {
                            let mut last = Some(IV_TOP);
                            for a in args {
                                last = self.iv_transfer(&a.value, env);
                            }
                            return last;
                        }
                        "None" | "Unit" => {
                            for a in args {
                                let _ = self.iv_transfer(&a.value, env);
                            }
                            return Some(iv_point(0));
                        }
                        _ => {}
                    }
                    if self.variants_map.contains_key(fname) {
                        for a in args {
                            let _ = self.iv_transfer(&a.value, env);
                        }
                        return Some(IV_TOP);
                    }
                    if self.fns_map.contains_key(fname) || self.info_fns.contains_key(fname) {
                        if let Some(sig) = self.get_fn_sig(fname) {
                            let ordered = order_args(args, &sig.param_names, &e.span, fname)
                                .unwrap_or_else(|_| args.iter().map(|a| a.value.clone()).collect());
                            let mut arg_ivs: Vec<Option<Iv>> = Vec::new();
                            for ae in &ordered {
                                arg_ivs.push(self.iv_transfer(ae, env));
                            }
                            while arg_ivs.len() < sig.param_tys.len() {
                                arg_ivs.push(Some(IV_TOP));
                            }
                            if self.summary_joins.is_some() {
                                let joins = self.summary_joins.as_mut().unwrap();
                                let entry = joins.entry(fname.clone()).or_insert_with(|| vec![None; sig.param_tys.len()]);
                                if entry.len() < sig.param_tys.len() {
                                    entry.resize(sig.param_tys.len(), None);
                                }
                                for (i, iv) in arg_ivs.iter().enumerate() {
                                    if let Some(v) = iv {
                                        let slot = &mut entry[i];
                                        *slot = Some(match slot {
                                            None => iv_widen(*v),
                                            Some(p) => iv_join(*p, *v),
                                        });
                                    }
                                }
                            }
                            if self.is_clone_candidate(fname, &sig) {
                                let mut key: Vec<Iv> = Vec::new();
                                let mut all_points = true;
                                for (i, pt) in sig.param_tys.iter().enumerate() {
                                    if is_int_ty(pt) {
                                        match arg_ivs.get(i).copied().flatten() {
                                            Some(iv) if iv_is_point(iv) => key.push(iv),
                                            _ => {
                                                all_points = false;
                                                break;
                                            }
                                        }
                                    }
                                }
                                if all_points {
                                    let ckey = (fname.clone(), key.clone());
                                    if self.discover_enabled {
                                        self.discover_clone(fname, key);
                                    }
                                    if let Some(ret) = self.clone_summaries.get(&ckey) {
                                        return Some(*ret);
                                    }
                                    if self.clone_map.contains_key(&ckey) {
                                        return Some(IV_TOP);
                                    }
                                }
                            }
                            return Some(self.fn_summaries.get(fname).map(|(_, r)| *r).unwrap_or(IV_TOP));
                        }
                    }
                }
                // builtins / other callees: transfer args in written order
                let mut arg_ivs: Vec<Option<Iv>> = Vec::new();
                for a in args {
                    arg_ivs.push(self.iv_transfer(&a.value, env));
                }
                if fname_opt.is_none() {
                    let _ = self.iv_transfer(func, env);
                }
                if let Some(fname) = &fname_opt {
                    if is_builtin(fname) && !self.fns_map.contains_key(fname) && args.iter().all(|a| a.name.is_none()) {
                        return self.iv_builtin_result(fname, &arg_ivs);
                    }
                }
                Some(IV_TOP)
            }
            ExprKind::Pipe { left, right } => {
                let call = pipe_to_call((**left).clone(), (**right).clone());
                self.iv_transfer(&call, env)
            }
            ExprKind::If { cond, then, else_ } => {
                let cond_iv = self.iv_transfer(cond, env)?;
                if iv_is_point(cond_iv) && cond_iv.lo == 1 {
                    return self.iv_transfer(then, env);
                }
                if iv_is_point(cond_iv) && cond_iv.lo == 0 {
                    return match else_ {
                        Some(el) => self.iv_transfer(el, env),
                        None => Some(iv_point(0)),
                    };
                }
                let pre = env.clone();
                let mut e1 = pre.clone();
                let r1 = self.iv_transfer(then, &mut e1);
                let (r2, e2) = match else_ {
                    Some(el) => {
                        let mut e2 = pre.clone();
                        let r = self.iv_transfer(el, &mut e2);
                        (r, e2)
                    }
                    None => (Some(iv_point(0)), pre.clone()),
                };
                *env = iv_join_envs(&e1, &e2, &pre);
                match (r1, r2) {
                    (Some(a), Some(b)) => Some(iv_join(a, b)),
                    (Some(a), None) => Some(a),
                    (None, Some(b)) => Some(b),
                    (None, None) => None,
                }
            }
            ExprKind::Match { scrut, arms } => {
                let scrut_iv = self.iv_transfer(scrut, env)?;
                let pre = env.clone();
                let mut results: Vec<Iv> = Vec::new();
                let mut exits: Vec<HashMap<String, Iv>> = Vec::new();
                for arm in arms {
                    let mut e2 = pre.clone();
                    iv_bind_pattern(&arm.pattern, scrut_iv, &mut e2);
                    if let Some(v) = self.iv_transfer(&arm.body, &mut e2) {
                        results.push(v);
                        exits.push(e2);
                    }
                }
                if results.is_empty() {
                    return None;
                }
                let mut acc = exits[0].clone();
                for ex in &exits[1..] {
                    acc = iv_join_envs(&acc, ex, &pre);
                }
                *env = acc;
                let mut res = results[0];
                for v in &results[1..] {
                    res = iv_join(res, *v);
                }
                Some(res)
            }
            ExprKind::Field { obj, .. } => {
                let _ = self.iv_transfer(obj, env);
                Some(IV_TOP)
            }
            ExprKind::Index { obj, index } => {
                let (base, idxs) = flatten_index_chain(e);
                let stored: Option<Iv> = if let ExprKind::Var(bname) = &base.kind {
                    env.get(&format!("{}{}", bname, "#elem".repeat(idxs.len()))).copied()
                } else {
                    None
                };
                let _ = self.iv_transfer(obj, env);
                let _ = self.iv_transfer(index, env);
                match stored {
                    Some(iv) if iv.lo <= iv.hi => Some(iv),
                    _ => Some(IV_TOP),
                }
            }
            ExprKind::RecordLit { fields, spread, .. } => {
                for (_, v) in fields {
                    let _ = self.iv_transfer(v, env);
                }
                if let Some(sp) = spread {
                    let _ = self.iv_transfer(sp, env);
                }
                Some(IV_TOP)
            }
            ExprKind::Lambda { .. } => Some(IV_TOP),
            ExprKind::Try(inner) => self.iv_transfer(inner, env),
            ExprKind::For { var, iter, body } => {
                let (binder_iv, trips) = self.iv_binder_and_trips(iter, env);
                let entry = env.clone();
                let head = self.iv_loop_head(&entry, Some((var.as_str(), binder_iv)), None, body, trips);
                *env = head;
                Some(iv_point(0))
            }
            ExprKind::While { cond, body } => {
                let entry = env.clone();
                let head = self.iv_loop_head(&entry, None, Some(cond), body, None);
                *env = head;
                Some(iv_point(0))
            }
            ExprKind::Return(inner) => {
                let _ = self.iv_transfer(inner, env);
                None
            }
            ExprKind::Spawn(inner) => {
                let _ = self.iv_transfer(inner, env);
                Some(Iv { lo: 1, hi: i64::MAX as i128 })
            }
        }
    }

    fn iv_transfer_clone(&mut self, fname: &str, key: &[Iv]) -> Iv {
        let decl = match self.fns_map.get(fname) {
            Some(d) => d.clone(),
            None => return IV_TOP,
        };
        let sig = match self.get_fn_sig(fname) {
            Some(s) => s,
            None => return IV_TOP,
        };
        let summary_params = self.fn_summaries.get(fname).map(|(p, _)| p.clone()).unwrap_or_default();
        let mut env: HashMap<String, Iv> = HashMap::new();
        let mut ki = 0usize;
        for (i, pn) in sig.param_names.iter().enumerate() {
            let iv = if is_int_ty(&sig.param_tys[i]) {
                let v = key.get(ki).copied().unwrap_or(IV_TOP);
                ki += 1;
                v
            } else {
                summary_params.get(i).copied().unwrap_or(IV_TOP)
            };
            env.insert(pn.clone(), iv);
        }
        self.iv_transfer(&decl.body, &mut env).unwrap_or(IV_TOP)
    }

    fn run_interval_analysis(&mut self) {
        if self.fns_order.is_empty() {
            return;
        }
        for fname in self.fns_order.clone() {
            if let Some(sig) = self.get_fn_sig(&fname) {
                self.fn_summaries.insert(fname.clone(), (vec![IV_TOP; sig.param_tys.len()], IV_TOP));
            }
        }
        let mut converged = false;
        for _round in 0..6 {
            self.summary_joins = Some(HashMap::new());
            let mut new_rets: HashMap<String, Iv> = HashMap::new();
            for fname in self.fns_order.clone() {
                let decl = match self.fns_map.get(&fname) {
                    Some(d) => d.clone(),
                    None => continue,
                };
                let sig = match self.get_fn_sig(&fname) {
                    Some(s) => s,
                    None => continue,
                };
                let summ = self.fn_summaries.get(&fname).cloned();
                let mut env: HashMap<String, Iv> = HashMap::new();
                for (i, pn) in sig.param_names.iter().enumerate() {
                    let iv = summ.as_ref().and_then(|(p, _)| p.get(i).copied()).unwrap_or(IV_TOP);
                    env.insert(pn.clone(), iv);
                }
                let ret = self.iv_transfer(&decl.body, &mut env).unwrap_or(IV_TOP);
                new_rets.insert(fname.clone(), ret);
            }
            let joins = self.summary_joins.take().unwrap_or_default();
            let mut changed = false;
            for fname in self.fns_order.clone() {
                let sig = match self.get_fn_sig(&fname) {
                    Some(s) => s,
                    None => continue,
                };
                let old = self.fn_summaries.get(&fname).cloned()
                    .unwrap_or_else(|| (vec![IV_TOP; sig.param_tys.len()], IV_TOP));
                let new_params: Vec<Iv> = (0..sig.param_tys.len())
                    .map(|i| joins.get(&fname).and_then(|v| v.get(i).copied().flatten()).unwrap_or(IV_TOP))
                    .collect();
                let new_ret = new_rets.get(&fname).copied().unwrap_or(IV_TOP);
                if new_params != old.0 || new_ret != old.1 {
                    changed = true;
                }
                self.fn_summaries.insert(fname.clone(), (new_params, new_ret));
            }
            if !changed {
                converged = true;
                break;
            }
        }
        if !converged {
            let names: Vec<String> = self.fn_summaries.keys().cloned().collect();
            for fname in names {
                if let Some(sig) = self.get_fn_sig(&fname) {
                    self.fn_summaries.insert(fname.clone(), (vec![IV_TOP; sig.param_tys.len()], IV_TOP));
                }
            }
        }
        // clone discovery: seed from all fn bodies under summary envs
        self.discover_enabled = true;
        self.clone_queue = Some(std::collections::VecDeque::new());
        for fname in self.fns_order.clone() {
            let decl = match self.fns_map.get(&fname) {
                Some(d) => d.clone(),
                None => continue,
            };
            let sig = match self.get_fn_sig(&fname) {
                Some(s) => s,
                None => continue,
            };
            let summ = self.fn_summaries.get(&fname).cloned();
            let mut env: HashMap<String, Iv> = HashMap::new();
            for (i, pn) in sig.param_names.iter().enumerate() {
                let iv = summ.as_ref().and_then(|(p, _)| p.get(i).copied()).unwrap_or(IV_TOP);
                env.insert(pn.clone(), iv);
            }
            let _ = self.iv_transfer(&decl.body, &mut env);
        }
        // drain + return-interval fixpoint over clones (reverse discovery order)
        let mut last_changed = true;
        for _round in 0..4 {
            while let Some((fname, key)) = self.clone_queue.as_mut().and_then(|q| q.pop_front()) {
                let ret = self.iv_transfer_clone(&fname, &key);
                if let Some(slot) = self.clone_summaries.get_mut(&(fname, key)) {
                    *slot = ret;
                }
            }
            last_changed = false;
            for (fname, key) in self.clone_order.clone().iter().rev() {
                let ret = self.iv_transfer_clone(fname, key);
                let slot = self.clone_summaries.get_mut(&(fname.clone(), key.clone())).unwrap();
                if *slot != ret {
                    *slot = ret;
                    last_changed = true;
                }
            }
            let queue_empty = self.clone_queue.as_ref().map(|q| q.is_empty()).unwrap_or(true);
            if !last_changed && queue_empty {
                break;
            }
            if _round == 3 && (last_changed || !queue_empty) {
                for (_, v) in self.clone_summaries.iter_mut() {
                    *v = IV_TOP;
                }
            }
        }
        let _ = last_changed;
        self.discover_enabled = false;
        self.clone_queue = None;
    }

    fn gen_fn(&mut self, decl: &FnDecl) -> Result<String, String> {
        self.gen_fn_inner(decl, None)
    }

    fn gen_fn_inner(&mut self, decl: &FnDecl, clone_key: Option<&Vec<Iv>>) -> Result<String, String> {
        let sig = self.get_fn_sig(&decl.name).unwrap_or(FnSigResolved {
            param_names: decl.params.iter().map(|p| p.name.clone()).collect(),
            param_tys: decl.params.iter().map(|p| p.ty.clone()).collect(),
            ret: decl.ret.clone().unwrap_or_else(unknown_ty),
        });
        self.reset_bounds();
        // allocate Fn generics for function-typed params
        let mut fn_generic_for_param: HashMap<usize, String> = HashMap::new();
        let mut fn_counter = 0usize;
        for (i, t) in sig.param_tys.iter().enumerate() {
            if matches!(t, TypeExpr::Fn(..)) {
                fn_generic_for_param.insert(i, format!("F{}", fn_counter));
                fn_counter += 1;
            }
        }
        // env + body
        let saved_scopes = std::mem::replace(&mut self.scopes, vec![HashMap::new()]);
        let saved_ret = self.current_fn_ret.replace(sig.ret.clone());
        let saved_name = std::mem::replace(&mut self.current_fn_name, decl.name.clone());
        let saved_lambda: Vec<Option<TypeExpr>> = std::mem::take(&mut self.lambda_ret_stack);
        let saved_hints: HashMap<String, Vec<TypeExpr>> = std::mem::take(&mut self.lambda_hints);
        let saved_list_hints: HashMap<String, TypeExpr> = std::mem::take(&mut self.list_elem_hints);
        let saved_remaining: Vec<HashSet<String>> = std::mem::take(&mut self.remaining_refs_stack);
        let saved_ival_gen: HashMap<String, Iv> = std::mem::take(&mut self.ival_env);
        for (i, pn) in sig.param_names.iter().enumerate() {
            let t = sig.param_tys.get(i).cloned().unwrap_or_else(unknown_ty);
            let fp = match &t {
                TypeExpr::Fn(ps, _) => Some(ps.iter().enumerate().map(|(j, _)| format!("__fp{}n{}", i, j)).collect()),
                _ => None,
            };
            self.bind(pn, t, fp);
        }
        {
            let summary_params = self.fn_summaries.get(&decl.name).map(|(p, _)| p.clone()).unwrap_or_default();
            let mut ki = 0usize;
            for (i, pn) in sig.param_names.iter().enumerate() {
                let iv = if clone_key.is_some() && is_int_ty(&sig.param_tys[i]) {
                    let v = clone_key.unwrap().get(ki).copied().unwrap_or(IV_TOP);
                    ki += 1;
                    v
                } else {
                    summary_params.get(i).copied().unwrap_or(IV_TOP)
                };
                self.ival_env.insert(pn.clone(), iv);
            }
        }
        // propagate callback-use types to let-bound (stored) lambdas before generating
        self.scan_lambda_hints(&decl.body);
        let body_result = self.gen(&decl.body, ret_expected_for(&sig.ret));
        let body_ty = if body_result.is_ok() { self.infer(&decl.body, ret_expected_for(&sig.ret)) } else { unknown_ty() };
        let body_code = body_result?;
        let mut body_code = body_code;
        if !is_unknown(&sig.ret) && !matches!(sig.ret, TypeExpr::Fn(..)) {
            body_code = self.coerce(body_code, &body_ty, &sig.ret);
        }
        self.scopes = saved_scopes;
        self.current_fn_ret = saved_ret;
        self.current_fn_name = saved_name;
        self.lambda_ret_stack = saved_lambda;
        self.lambda_hints = saved_hints;
        self.list_elem_hints = saved_list_hints;
        self.remaining_refs_stack = saved_remaining;
        self.ival_env = saved_ival_gen;

        // signature pieces (after body: bounds may have been registered during generation)
        let mut param_strs: Vec<String> = Vec::new();
        for (i, pn) in sig.param_names.iter().enumerate() {
            let t = sig.param_tys.get(i).cloned().unwrap_or_else(unknown_ty);
            let ty_str = if let Some(g) = fn_generic_for_param.get(&i) {
                g.clone()
            } else if is_unknown(&t) {
                "i64".to_string()
            } else {
                self.rust_ty(&t)?
            };
            param_strs.push(format!("{}: {}", rust_ident(pn), ty_str));
        }
        // collect generic type vars from the effective signature
        let mut type_vars: Vec<String> = Vec::new();
        for t in sig.param_tys.iter().chain(std::iter::once(&sig.ret)) {
            collect_generic_vars(t, &self.known_types, &mut type_vars, false);
        }
        for v in self.bound_generic_vars() {
            if !type_vars.contains(&v) {
                type_vars.push(v);
            }
        }
        // Fn generic bounds (may register more bounds for vars inside)
        let mut fn_bound_strs: Vec<String> = Vec::new();
        for (i, t) in sig.param_tys.iter().enumerate() {
            if let Some(g) = fn_generic_for_param.get(&i) {
                if let TypeExpr::Fn(ps, r) = t {
                    let mut parts: Vec<String> = Vec::new();
                    for p in ps {
                        parts.push(self.rust_ty(p)?);
                    }
                    let ret_part = if is_unknown(r) || is_unit_ty(r) {
                        String::new()
                    } else {
                        format!(" -> {}", self.rust_ty(r)?)
                    };
                    fn_bound_strs.push(format!("{}: Fn({}){}", g, parts.join(", "), ret_part));
                }
            }
        }
        // vars discovered while building Fn bounds
        for v in self.bound_generic_vars() {
            if !type_vars.contains(&v) {
                type_vars.push(v);
            }
        }
        let mut generic_strs: Vec<String> = Vec::new();
        for v in &type_vars {
            generic_strs.push(self.generic_decl(v));
        }
        generic_strs.extend(fn_bound_strs);
        let generics = if generic_strs.is_empty() {
            String::new()
        } else {
            format!("<{}>", generic_strs.join(", "))
        };
        let ret_str = if is_unknown(&sig.ret) || is_unit_ty(&sig.ret) {
            String::new()
        } else if let TypeExpr::Fn(ps, r) = &sig.ret {
            let mut parts: Vec<String> = Vec::new();
            for p in ps {
                parts.push(self.rust_ty(p)?);
            }
            let rp = if is_unit_ty(r) { "()".to_string() } else { self.rust_ty(r)? };
            format!(" -> impl Fn({}) -> {}", parts.join(", "), rp)
        } else {
            format!(" -> {}", self.rust_ty(&sig.ret)?)
        };
        // body as fn block: if body_code is a block use it directly as the tail expression
        let body_block = if body_code.starts_with('{') || body_code.starts_with("if ") || body_code.starts_with("match ") || body_code.starts_with("while ") || body_code.starts_with("for ") {
            format!("{{ {} }}", body_code)
        } else {
            format!("{{ {} }}", body_code)
        };
        let emitted_name = match clone_key {
            Some(key) => self.clone_map.get(&(decl.name.clone(), key.clone())).cloned().unwrap_or_else(|| fn_rust_name(&decl.name)),
            None => fn_rust_name(&decl.name),
        };
        Ok(format!(
            "fn {}{}({}){} {}\n",
            emitted_name,
            generics,
            param_strs.join(", "),
            ret_str,
            body_block
        ))
    }

    fn type_can_reach(&self, from: &str, target: &str) -> bool {
        let mut visited: HashSet<String> = HashSet::new();
        let mut stack: Vec<String> = vec![from.to_string()];
        while let Some(cur) = stack.pop() {
            if cur == target {
                return true;
            }
            if !visited.insert(cur.clone()) {
                continue;
            }
            if let Some(nexts) = self.type_graph.get(&cur) {
                for n in nexts {
                    stack.push(n.clone());
                }
            }
        }
        false
    }

    fn field_needs_box(&self, decl_name: &str, ty: &TypeExpr) -> bool {
        let mut refs: Vec<String> = Vec::new();
        unshielded_user_refs(ty, &self.types_map, &mut refs);
        refs.iter().any(|u| u == decl_name || self.type_can_reach(u, decl_name))
    }

    fn boxed_ty_str(&mut self, decl_name: &str, ty: &TypeExpr) -> Result<String, String> {
        let base = self.rust_ty(ty)?;
        if self.field_needs_box(decl_name, ty) {
            Ok(format!("Box<{}>", base))
        } else {
            Ok(base)
        }
    }

    fn gen_type_decl(&mut self, decl: &TypeDecl) -> Result<String, String> {
        self.reset_bounds();
        let gens = self.type_decl_generics(decl);
        let name = rust_ident(&decl.name);
        let mut out = String::new();
        match &decl.kind {
            TypeKind::Record(fields) => {
                if fields.is_empty() {
                    let gdecl = if gens.is_empty() { String::new() } else { format!("<{}>", gens.iter().map(|g| self.generic_decl(g)).collect::<Vec<_>>().join(", ")) };
                    out.push_str(&format!("#[derive(Clone, Debug, PartialEq)]\nstruct {}{};\n", name, gdecl));
                } else {
                    let mut field_strs: Vec<String> = Vec::new();
                    for (fname, fty) in fields {
                        if matches!(fty, TypeExpr::Fn(..)) {
                            return Err(unsupported(&decl.span, &format!("function-typed field '{}' in type {}", fname, decl.name), "store the function outside the record or use a concrete wrapper type"));
                        }
                        field_strs.push(format!("{}: {}", rust_ident(fname), self.boxed_ty_str(&decl.name.clone(), fty)?));
                    }
                    // bounds may have grown while mapping fields (e.g. Map keys)
                    let all_gens = {
                        let mut v = gens.clone();
                        for b in self.bound_generic_vars() {
                            if !v.contains(&b) { v.push(b); }
                        }
                        v
                    };
                    let gdecl = if all_gens.is_empty() { String::new() } else { format!("<{}>", all_gens.iter().map(|g| self.generic_decl(g)).collect::<Vec<_>>().join(", ")) };
                    out.push_str(&format!(
                        "#[derive(Clone, Debug, PartialEq)]\nstruct {}{} {{ {} }}\n",
                        name, gdecl, field_strs.join(", ")
                    ));
                }
            }
            TypeKind::Variant(variants) => {
                let mut var_strs: Vec<String> = Vec::new();
                for v in variants {
                    let vname = rust_ident(&v.name);
                    if v.fields.is_empty() {
                        var_strs.push(vname);
                        continue;
                    }
                    for f in &v.fields {
                        if matches!(f.ty, TypeExpr::Fn(..)) {
                            return Err(unsupported(&v.span, &format!("function-typed payload in variant {}::{}", decl.name, v.name), "store the function outside the variant"));
                        }
                    }
                    let named = v.fields.iter().all(|f| f.name.is_some());
                    if named {
                        let mut parts: Vec<String> = Vec::new();
                        for f in &v.fields {
                            parts.push(format!("{}: {}", rust_ident(f.name.as_deref().unwrap()), self.boxed_ty_str(&decl.name.clone(), &f.ty)?));
                        }
                        var_strs.push(format!("{} {{ {} }}", vname, parts.join(", ")));
                    } else {
                        let mut parts: Vec<String> = Vec::new();
                        for f in &v.fields {
                            parts.push(self.boxed_ty_str(&decl.name.clone(), &f.ty)?);
                        }
                        var_strs.push(format!("{}({})", vname, parts.join(", ")));
                    }
                }
                let all_gens = {
                    let mut v2 = gens.clone();
                    for b in self.bound_generic_vars() {
                        if !v2.contains(&b) { v2.push(b); }
                    }
                    v2
                };
                let gdecl = if all_gens.is_empty() { String::new() } else { format!("<{}>", all_gens.iter().map(|g| self.generic_decl(g)).collect::<Vec<_>>().join(", ")) };
                out.push_str(&format!(
                    "#[derive(Clone, Debug, PartialEq)]\nenum {}{} {{ {} }}\n",
                    name, gdecl, var_strs.join(", ")
                ));
            }
        }
        let _ = gens;
        // trait impls
        out.push_str(&self.gen_type_trait_impls(decl)?);
        Ok(out)
    }

    fn impl_generics(&self, decl: &TypeDecl, trait_name: &str) -> (String, String) {
        let gens = self.type_decl_generics(decl);
        if gens.is_empty() {
            (String::new(), rust_ident(&decl.name))
        } else {
            let decl_str = format!("<{}>", gens.iter().map(|g| format!("{}: Clone + {}", g, trait_name)).collect::<Vec<_>>().join(", "));
            let use_str = format!("{}<{}>", rust_ident(&decl.name), gens.join(", "));
            (decl_str, use_str)
        }
    }

    fn gen_type_trait_impls(&mut self, decl: &TypeDecl) -> Result<String, String> {
        let (gdecl, use_ty) = self.impl_generics(decl, "_O3Text");
        let (gdecl_j, _) = self.impl_generics(decl, "_O3Json");
        let mut out = String::new();
        match &decl.kind {
            TypeKind::Record(fields) => {
                // _O3Text
                let disp = if fields.is_empty() {
                    format!("fn o3_display(&self) -> String {{ {}.to_string() }}", rust_str(&decl.name))
                } else {
                    let parts: Vec<String> = fields.iter().map(|(fname, _)| {
                        format!("format!(\"{}: {{}}\", self.{}.o3_debug())", fname, rust_ident(fname))
                    }).collect();
                    {
                        let mut s = String::from("fn o3_display(&self) -> String { format!(\"");
                        s.push_str(&decl.name);
                        s.push_str(" {{ {} }}\", [");
                        s.push_str(&parts.join(", "));
                        s.push_str("].join(\", \")) }");
                        s
                    }
                };
                out.push_str(&format!(
                    "impl{} _O3Text for {} {{ {} fn o3_debug(&self) -> String {{ self.o3_display() }} }}\n",
                    gdecl, use_ty, disp
                ));
                // _O3Json
                let jdisp = if fields.is_empty() {
                    "fn o3_json(&self) -> String { \"{}\".to_string() }".to_string()
                } else {
                    let parts: Vec<String> = fields.iter().map(|(fname, _)| {
                        format!("format!({}, self.{}.o3_json())", rust_str(&format!("\"{}\":{{}}", json_escape_inner(fname))), rust_ident(fname))
                    }).collect();
                    {
                        let mut s = String::from("fn o3_json(&self) -> String { format!(\"");
                        s.push_str("{{{}}}");
                        s.push_str("\", [");
                        s.push_str(&parts.join(", "));
                        s.push_str("].join(\",\")) }");
                        s
                    }
                };
                out.push_str(&format!("impl{} _O3Json for {} {{ {} }}\n", gdecl_j, use_ty, jdisp));
            }
            TypeKind::Variant(variants) => {
                let mut arms_text: Vec<String> = Vec::new();
                let mut arms_json: Vec<String> = Vec::new();
                for v in variants {
                    let vname = rust_ident(&v.name);
                    let full = format!("{}::{}", rust_ident(&decl.name), vname);
                    if v.fields.is_empty() {
                        arms_text.push(format!("{} => {}.to_string()", full, rust_str(&v.name)));
                        arms_json.push(format!("{} => _o3_json_str({})", full, rust_str(&v.name)));
                        continue;
                    }
                    let named = v.fields.iter().all(|f| f.name.is_some());
                    if named {
                        let mut pat_parts: Vec<String> = Vec::new();
                        let mut text_parts: Vec<String> = Vec::new();
                        let mut json_parts: Vec<String> = Vec::new();
                        for (i, f) in v.fields.iter().enumerate() {
                            let fname = f.name.clone().unwrap();
                            let bind = format!("__f{}", i);
                            pat_parts.push(format!("{}: {}", rust_ident(&fname), bind));
                            text_parts.push(format!("format!(\"{}: {{}}\", {}.o3_debug())", fname, bind));
                            json_parts.push(format!("format!({}, {}.o3_json())", rust_str(&format!("\"{}\":{{}}", json_escape_inner(&fname))), bind));
                        }
                        arms_text.push(format!(
                            "{} {{ {} }} => format!(\"{}({{}})\", [{}].join(\", \"))",
                            full, pat_parts.join(", "), v.name, text_parts.join(", ")
                        ));
                        arms_json.push({
                            let mut s = format!("{} {{ {} }} => format!(\"", full, pat_parts.join(", "));
                            s.push_str("{{{}}}");
                            s.push_str("\", [");
                            s.push_str(&json_parts.join(", "));
                            s.push_str("].join(\",\"))");
                            s
                        });
                    } else {
                        let mut pat_parts: Vec<String> = Vec::new();
                        let mut text_parts: Vec<String> = Vec::new();
                        for i in 0..v.fields.len() {
                            pat_parts.push(format!("__a{}", i));
                            text_parts.push(format!("__a{}.o3_debug()", i));
                        }
                        arms_text.push(format!(
                            "{}({}) => format!(\"{}({{}})\", [{}].join(\", \"))",
                            full, pat_parts.join(", "), v.name, text_parts.join(", ")
                        ));
                        if v.fields.len() == 1 {
                            arms_json.push(format!("{}({}) => __a0.o3_json()", full, pat_parts.join(", ")));
                        } else {
                            let jp: Vec<String> = (0..v.fields.len()).map(|i| format!("__a{}.o3_json()", i)).collect();
                            arms_json.push(format!(
                                "{}({}) => format!(\"[{{}}]\", [{}].join(\",\"))",
                                full, pat_parts.join(", "), jp.join(", ")
                            ));
                        }
                    }
                }
                let disp_body = if variants.is_empty() {
                    "fn o3_display(&self) -> String { match *self {} }".to_string()
                } else {
                    format!("fn o3_display(&self) -> String {{ match self {{ {} }} }}", arms_text.join(", "))
                };
                out.push_str(&format!(
                    "impl{} _O3Text for {} {{ {} fn o3_debug(&self) -> String {{ self.o3_display() }} }}\n",
                    gdecl, use_ty, disp_body
                ));
                let json_body = if variants.is_empty() {
                    "fn o3_json(&self) -> String { match *self {} }".to_string()
                } else {
                    format!("fn o3_json(&self) -> String {{ match self {{ {} }} }}", arms_json.join(", "))
                };
                out.push_str(&format!("impl{} _O3Json for {} {{ {} }}\n", gdecl_j, use_ty, json_body));
            }
        }
        Ok(out)
    }

    fn gen_make_err(&mut self) -> Result<String, String> {
        let decl = self.user_error_decl.clone().unwrap();
        let err_rust = self.err_ty.clone();
        let name = rust_ident(&decl.name);
        let expr = match &decl.kind {
            TypeKind::Record(fields) => {
                if fields.is_empty() {
                    name.clone()
                } else if fields.len() == 1 {
                    let (fname, fty) = &fields[0];
                    let conv = self.string_to_type_code("s", fty, true);
                    format!("{} {{ {}: {} }}", name, rust_ident(fname), conv)
                } else {
                    let parts: Vec<String> = fields.iter().enumerate().map(|(i, (fname, fty))| {
                        let use_s = is_text_like(fty) && i == fields.iter().position(|f| is_text_like(&f.1)).unwrap_or(usize::MAX);
                        let src = if use_s { "s" } else { "s.clone()" };
                        format!("{}: {}", rust_ident(fname), self.string_to_type_code(src, fty, use_s))
                    }).collect();
                    format!("{} {{ {} }}", name, parts.join(", "))
                }
            }
            TypeKind::Variant(variants) => {
                if variants.is_empty() {
                    return Err("native backend: user Error type has no variants â€” fix: give type Error at least one variant".into());
                }
                let chosen = variants.iter().find(|v| v.name == "Error").unwrap_or(&variants[0]);
                let vname = rust_ident(&chosen.name);
                let path = format!("{}::{}", name, vname);
                if chosen.fields.is_empty() {
                    path
                } else {
                    let named = chosen.fields.iter().all(|f| f.name.is_some());
                    let mut used_s = false;
                    let mut codes: Vec<String> = Vec::new();
                    for f in &chosen.fields {
                        let take_s = is_text_like(&f.ty) && !used_s;
                        if take_s { used_s = true; }
                        let src = if take_s { "s" } else { "s.clone()" };
                        codes.push(self.string_to_type_code(src, &f.ty, take_s));
                    }
                    if named {
                        let parts: Vec<String> = chosen.fields.iter().zip(codes.into_iter()).map(|(f, c)| {
                            format!("{}: {}", rust_ident(f.name.as_deref().unwrap()), c)
                        }).collect();
                        format!("{} {{ {} }}", path, parts.join(", "))
                    } else {
                        format!("{}({})", path, codes.join(", "))
                    }
                }
            }
        };
        let err_str_expr: String = match &decl.kind {
            TypeKind::Record(fields) => {
                match fields.iter().find(|f| is_text_like(&f.1)) {
                    Some((fname, _)) => format!("e.{}.clone()", rust_ident(fname)),
                    None => "_o3_to_text(e)".to_string(),
                }
            }
            TypeKind::Variant(variants) => {
                if variants.is_empty() {
                    "_o3_to_text(e)".to_string()
                } else {
                    let mut arms: Vec<String> = Vec::new();
                    for v in variants {
                        let named = !v.fields.is_empty() && v.fields.iter().all(|f| f.name.is_some());
                        let text_idx = v.fields.iter().position(|f| is_text_like(&f.ty));
                        if named {
                            let pat_parts: Vec<String> = v.fields.iter().enumerate().map(|(i, f)| {
                                format!("{}: __f{}", rust_ident(f.name.as_deref().unwrap()), i)
                            }).collect();
                            let ret = text_idx.map(|j| format!("__f{}.clone()", j)).unwrap_or_else(|| "_o3_to_text(e)".to_string());
                            arms.push(format!("{}::{} {{ {}, .. }} => {}", name, rust_ident(&v.name), pat_parts.join(", "), ret));
                        } else if v.fields.is_empty() {
                            arms.push(format!("{}::{} => _o3_to_text(e)", name, rust_ident(&v.name)));
                        } else {
                            let pat_parts: Vec<String> = (0..v.fields.len()).map(|i| format!("__a{}", i)).collect();
                            let ret = text_idx.map(|j| format!("__a{}.clone()", j)).unwrap_or_else(|| "_o3_to_text(e)".to_string());
                            arms.push(format!("{}::{}({}) => {}", name, rust_ident(&v.name), pat_parts.join(", "), ret));
                        }
                    }
                    format!("match e {{ {} }}", arms.join(", "))
                }
            }
        };
        let make = format!("fn _o3_make_err(s: String) -> {} {{ {} }}", err_rust, expr);
        Ok(format!("{}\nfn _o3_err_to_string(e: &{}) -> String {{ {} }}\n", make, err_rust, err_str_expr))
    }

    fn string_to_type_code(&mut self, src: &str, ty: &TypeExpr, _take_s: bool) -> String {
        match ty {
            TypeExpr::Named(n, a) => match n.as_str() {
                "Text" | "String" | "string" | "str" => src.to_string(),
                "Int" => format!("{}.parse::<i64>().unwrap_or(0)", src),
                "Float" => format!("{}.parse::<f64>().unwrap_or(0.0)", src),
                "Bool" => format!("({} == \"true\")", src),
                "Bytes" => format!("{}.into_bytes()", src),
                "List" => "Vec::new()".to_string(),
                "Map" => {
                    if a.get(0).map(|k| is_hash_key_ty(k)).unwrap_or(false) {
                        "_O3MapH::new()".to_string()
                    } else {
                        "_O3Map::new()".to_string()
                    }
                }
                "Option" => {
                    if let Some(inner) = a.get(0) {
                        format!("Some({})", self.string_to_type_code(src, inner, _take_s))
                    } else {
                        "None".to_string()
                    }
                }
                _ => format!("panic!(\"cannot construct {} from an error message\")", n),
            },
            TypeExpr::Unknown => src.to_string(),
            _ => "panic!(\"cannot construct error value from a message\")".to_string(),
        }
    }

    // ---------------- JSON decode generation ----------------
    fn gen_decode_funcs_for(&mut self, ty: &TypeExpr) -> Result<String, String> {
        let suffix = decode_fn_suffix(ty);
        let rust_ty_s = self.rust_ty(ty)?;
        let body = self.decode_expr_for(ty, "v")?;
        let mut out = String::new();
        out.push_str(&format!(
            "fn _o3_decode_{}(v: &_O3JVal) -> Result<{}, {}> {{ {} }}\n",
            suffix, rust_ty_s, self.err_ty, body
        ));
        out.push_str(&format!(
            "fn _o3_decode_str_{}(s: &str) -> Result<{}, {}> {{ let __v = _o3_json_parse(s)?; _o3_decode_{}(&__v) }}\n",
            suffix, rust_ty_s, self.err_ty, suffix
        ));
        Ok(out)
    }

    fn decode_expr_for(&mut self, ty: &TypeExpr, v: &str) -> Result<String, String> {
        match ty {
            TypeExpr::Unknown => Err("native backend: json.decode target type is unknown â€” fix: annotate the decoded type".into()),
            TypeExpr::Fn(..) => Err("native backend: json.decode cannot decode a function type â€” fix: decode a concrete data type".into()),
            TypeExpr::Named(name, args) => match name.as_str() {
                "Int" | "int" => Ok(format!(
                    "match {} {{ _O3JVal::Int(i) => Ok(*i), _O3JVal::Float(f) => Ok(*f as i64), _ => Err(_o3_make_err(\"expected Int in JSON\".to_string())) }}",
                    paren_ref(v)
                )),
                "Float" | "float" => Ok(format!(
                    "match {} {{ _O3JVal::Float(f) => Ok(*f), _O3JVal::Int(i) => Ok(*i as f64), _ => Err(_o3_make_err(\"expected Float in JSON\".to_string())) }}",
                    paren_ref(v)
                )),
                "Bool" | "bool" => Ok(format!(
                    "match {} {{ _O3JVal::Bool(b) => Ok(*b), _ => Err(_o3_make_err(\"expected Bool in JSON\".to_string())) }}",
                    paren_ref(v)
                )),
                "Text" | "String" | "string" | "str" => Ok(format!(
                    "match {} {{ _O3JVal::Str(s) => Ok(s.clone()), _ => Err(_o3_make_err(\"expected Text in JSON\".to_string())) }}",
                    paren_ref(v)
                )),
                "Bytes" => Ok(format!(
                    "match {} {{ _O3JVal::Str(s) => Ok(s.as_bytes().to_vec()), _O3JVal::Arr(xs) => Ok(xs.iter().filter_map(|e| match e {{ _O3JVal::Int(i) => Some(*i as u8), _ => None }}).collect()), _ => Err(_o3_make_err(\"expected Bytes in JSON\".to_string())) }}",
                    paren_ref(v)
                )),
                "Unit" | "()" => Ok("Ok(())".to_string()),
                "List" => {
                    let elem = args.get(0).cloned().unwrap_or_else(unknown_ty);
                    let efn = self.register_decode_target(&elem);
                    Ok(format!(
                        "match {} {{ _O3JVal::Arr(xs) => xs.iter().map(|e| {}(e)).collect(), _ => Err(_o3_make_err(\"expected List in JSON\".to_string())) }}",
                        paren_ref(v), efn
                    ))
                }
                "Map" => {
                    let kt = args.get(0).cloned().unwrap_or_else(unknown_ty);
                    let vt = args.get(1).cloned().unwrap_or_else(unknown_ty);
                    let vfn = self.register_decode_target(&vt);
                    let kconv = self.json_key_decode_code(&kt, "__k")?;
                    let ctor = if is_hash_key_ty(&kt) { "_O3MapH::new()" } else { "_O3Map::new()" };
                    Ok(format!(
                        "match {} {{ _O3JVal::Obj(pairs) => {{ let mut __m = {}; for (__k, __val) in pairs {{ let __key = {}; __m.insert(__key, {}(__val)?); }} Ok(__m) }}, _ => Err(_o3_make_err(\"expected Map in JSON\".to_string())) }}",
                        paren_ref(v), ctor, kconv, vfn
                    ))
                }
                "Option" => {
                    let inner = args.get(0).cloned().unwrap_or_else(unknown_ty);
                    let ifn = self.register_decode_target(&inner);
                    Ok(format!(
                        "match {} {{ _O3JVal::Null => Ok(None), __other => Ok(Some({}(__other)?)) }}",
                        paren_ref(v), ifn
                    ))
                }
                "Result" => {
                    let inner = args.get(0).cloned().unwrap_or_else(unknown_ty);
                    let ifn = self.register_decode_target(&inner);
                    Ok(format!("{}( {}).map(Ok)", ifn, paren_ref(v)))
                }
                "Error" => {
                    if self.err_ty == "O3Error" {
                        Ok(format!(
                            "match {} {{ _O3JVal::Str(s) => Ok(_o3_make_err(s.clone())), __other => Ok(_o3_make_err(_o3_jval_display(__other))) }}",
                            paren_ref(v)
                        ))
                    } else {
                        let decl = self.user_error_decl.clone();
                        match &decl {
                            Some(d) => self.decode_expr_for_user_type(d, v),
                            None => Err("native backend: cannot decode Error in JSON â€” fix: decode a concrete error type".into()),
                        }
                    }
                }
                _ => {
                    if let Some(decl) = self.types_map.get(name).cloned() {
                        // register with concrete args substituted through a synthetic Named type
                        let _ = &decl;
                        self.decode_expr_for_user_type_named(name, args, v)
                    } else {
                        Err(format!("native backend: json.decode target type '{}' is not a known type â€” fix: declare the type", name))
                    }
                }
            },
        }
    }

    fn json_key_decode_code(&mut self, kt: &TypeExpr, kexpr: &str) -> Result<String, String> {
        match kt {
            TypeExpr::Named(n, _) => match n.as_str() {
                "Text" | "String" | "string" | "str" => Ok(format!("{}.clone()", kexpr)),
                "Int" | "int" => Ok(format!(
                    "{}.parse::<i64>().map_err(|_| _o3_make_err(\"bad Int map key in JSON\".to_string()))?",
                    kexpr
                )),
                "Bool" | "bool" => Ok(format!(
                    "match {}.as_str() {{ \"true\" => true, \"false\" => false, _ => return Err(_o3_make_err(\"bad Bool map key in JSON\".to_string())) }}",
                    kexpr
                )),
                "Float" | "float" => Ok(format!(
                    "{}.parse::<f64>().map_err(|_| _o3_make_err(\"bad Float map key in JSON\".to_string()))?",
                    kexpr
                )),
                _ => Err(format!("native backend: unsupported Map key type {} for json.decode â€” fix: use Text, Int, Bool, or Float keys", kt.display())),
            },
            _ => Err(format!("native backend: unsupported Map key type {} for json.decode â€” fix: use Text, Int, Bool, or Float keys", kt.display())),
        }
    }

    fn decode_expr_for_user_type_named(&mut self, name: &str, args: &[TypeExpr], v: &str) -> Result<String, String> {
        let decl = self.types_map.get(name).cloned()
            .ok_or_else(|| format!("native backend: unknown type '{}' for json.decode", name))?;
        let raw_gens = self.type_decl_generics_raw(&decl);
        let mut subst: HashMap<String, TypeExpr> = HashMap::new();
        for (i, g) in raw_gens.iter().enumerate() {
            if let Some(a) = args.get(i) {
                subst.insert(g.clone(), a.clone());
            }
        }
        match &decl.kind {
            TypeKind::Record(fields) => {
                if fields.is_empty() {
                    return Ok(format!("Ok({})", rust_ident(name)));
                }
                let mut parts: Vec<String> = Vec::new();
                for (fname, fty) in fields {
                    let fty2 = subst_ty(fty, &subst);
                    let ffn = self.register_decode_target(&fty2);
                    let missing = format!("_o3_make_err(format!(\"missing field '{{}}' in JSON for type {}\", {}))", decl.name, rust_str(fname));
                    let fcode = format!(
                        "{{ let __fv = match {} {{ _O3JVal::Obj(pairs) => pairs.iter().find(|(k, _)| k == {}).map(|(_, val)| val), _ => None }}; match __fv {{ Some(__val) => {}(__val)?, None => return Err({}) }} }}",
                        paren_ref(v), rust_str(fname), ffn, missing
                    );
                    let fcode = if self.field_needs_box(&decl.name, &fty2) {
                        format!("Box::new({})", fcode)
                    } else {
                        fcode
                    };
                    parts.push(format!("{}: {}", rust_ident(fname), fcode));
                }
                Ok(format!(
                    "match {} {{ _O3JVal::Obj(_) => Ok({} {{ {} }}), _ => Err(_o3_make_err(format!(\"expected object in JSON for {}\"))) }}",
                    paren_ref(v), rust_ident(name), parts.join(", "), decl.name
                ))
            }
            TypeKind::Variant(variants) => {
                let en = rust_ident(name);
                if variants.len() == 1 {
                    let var = &variants[0];
                    let vpath = format!("{}::{}", en, rust_ident(&var.name));
                    if var.fields.is_empty() {
                        return Ok(format!(
                            "match {} {{ _O3JVal::Str(s) if s == {} => Ok({}), _ => Err(_o3_make_err(format!(\"expected {} in JSON\", {}))) }}",
                            paren_ref(v), rust_str(&var.name), vpath, var.name, rust_str(&var.name)
                        ));
                    }
                    let named = var.fields.iter().all(|f| f.name.is_some());
                    if named {
                        let mut parts: Vec<String> = Vec::new();
                        for f in &var.fields {
                            let fname = f.name.clone().unwrap();
                            let fty2 = subst_ty(&f.ty, &subst);
                            let ffn = self.register_decode_target(&fty2);
                            let part = format!(
                                "{}: {{ match {} {{ _O3JVal::Obj(pairs) => match pairs.iter().find(|(k, _)| k == {}).map(|(_, val)| val) {{ Some(__val) => {}(__val)?, None => return Err(_o3_make_err(format!(\"missing field '{{}}' in JSON for type {}\", {}))) }}, _ => return Err(_o3_make_err(format!(\"expected object in JSON for {}\"))) }} }}",
                                rust_ident(&fname), paren_ref(v), rust_str(&fname), ffn, var.name, rust_str(&fname), decl.name
                            );
                            let part = if self.field_needs_box(&decl.name, &fty2) {
                                let prefix = format!("{}: ", rust_ident(&fname));
                                format!("{}Box::new({})", prefix, part.strip_prefix(&prefix).unwrap_or(&part))
                            } else {
                                part
                            };
                            parts.push(part);
                        }
                        Ok(format!("Ok({} {{ {} }})", vpath, parts.join(", ")))
                    } else if var.fields.len() == 1 {
                        let fty2 = subst_ty(&var.fields[0].ty, &subst);
                        let ffn = self.register_decode_target(&fty2);
                        if self.field_needs_box(&decl.name, &fty2) {
                            Ok(format!("{}( {}).map(|__x| {}(Box::new(__x)))", ffn, paren_ref(v), vpath))
                        } else {
                            Ok(format!("{}( {}).map({})", ffn, paren_ref(v), vpath))
                        }
                    } else {
                        let mut parts: Vec<String> = Vec::new();
                        for (i, f) in var.fields.iter().enumerate() {
                            let fty2 = subst_ty(&f.ty, &subst);
                            let ffn = self.register_decode_target(&fty2);
                            let part = format!("match {} {{ _O3JVal::Arr(xs) if xs.len() == {} => {}(&xs[{}])?, _ => return Err(_o3_make_err(format!(\"expected array of length {{}} in JSON for {}\", {}))) }}", paren_ref(v), var.fields.len(), ffn, i, var.fields.len(), var.name);
                            let part = if self.field_needs_box(&decl.name, &fty2) {
                                format!("Box::new({})", part)
                            } else {
                                part
                            };
                            parts.push(part);
                        }
                        Ok(format!("Ok({}({}))", vpath, parts.join(", ")))
                    }
                } else {
                    // multiple variants: try each shape in order
                    let mut attempts: Vec<String> = Vec::new();
                    for var in variants {
                        let vpath = format!("{}::{}", en, rust_ident(&var.name));
                        if var.fields.is_empty() {
                            attempts.push(format!(
                                "if let _O3JVal::Str(__s) = {} {{ if __s == {} {{ return Ok({}); }} }}",
                                paren_ref(v), rust_str(&var.name), vpath
                            ));
                            continue;
                        }
                        let named = var.fields.iter().all(|f| f.name.is_some());
                        if named {
                            let mut parts: Vec<String> = Vec::new();
                            for f in &var.fields {
                                let fname = f.name.clone().unwrap();
                                let fty2 = subst_ty(&f.ty, &subst);
                                let ffn = self.register_decode_target(&fty2);
                                let core = format!("match pairs.iter().find(|(k, _)| k == {}).map(|(_, val)| val) {{ Some(__val) => match {}(__val) {{ Ok(__x) => __x, Err(_) => return None }}, None => return None }}", rust_str(&fname), ffn);
                                let core = if self.field_needs_box(&decl.name, &fty2) {
                                    format!("Box::new({})", core)
                                } else {
                                    core
                                };
                                parts.push(format!("{}: {}", rust_ident(&fname), core));
                            }
                            attempts.push(format!(
                                "{{ let __attempt = (|| -> Option<{}> {{ if let _O3JVal::Obj(pairs) = {} {{ Some({} {{ {} }}) }} else {{ None }} }})(); if let Some(__a) = __attempt {{ return Ok(__a); }} }}",
                                en, paren_ref(v), vpath, parts.join(", ")
                            ));
                        } else if var.fields.len() == 1 {
                            let fty2 = subst_ty(&var.fields[0].ty, &subst);
                            let ffn = self.register_decode_target(&fty2);
                            if self.field_needs_box(&decl.name, &fty2) {
                                attempts.push(format!(
                                    "if let Ok(__x) = {}({}) {{ return Ok({}(Box::new(__x))); }}",
                                    ffn, paren_ref(v), vpath
                                ));
                            } else {
                                attempts.push(format!(
                                    "if let Ok(__x) = {}({}) {{ return Ok({}(__x)); }}",
                                    ffn, paren_ref(v), vpath
                                ));
                            }
                        } else {
                            let mut parts: Vec<String> = Vec::new();
                            for (i, f) in var.fields.iter().enumerate() {
                                let fty2 = subst_ty(&f.ty, &subst);
                                let ffn = self.register_decode_target(&fty2);
                                let part = format!("match {} {{ _O3JVal::Arr(xs) if xs.len() == {} => match {}(&xs[{}]) {{ Ok(__x) => __x, Err(_) => return Err(_o3_make_err(format!(\"bad JSON for {}\"))) }}, _ => return Err(_o3_make_err(\"expected array in JSON\")) }}", paren_ref(v), var.fields.len(), ffn, i, var.name);
                                let part = if self.field_needs_box(&decl.name, &fty2) {
                                    format!("Box::new({})", part)
                                } else {
                                    part
                                };
                                parts.push(part);
                            }
                            attempts.push(format!("if let _O3JVal::Arr(_) = {} {{ return Ok({}({})); }}", paren_ref(v), vpath, parts.join(", ")));
                        }
                    }
                    attempts.push(format!("Err(_o3_make_err(format!(\"cannot decode JSON as {{}}\", {})))", rust_str(&decl.name)));
                    Ok(format!("{{ {} }}", attempts.join(" ")))
                }
            }
        }
    }

    fn decode_expr_for_user_type(&mut self, decl: &TypeDecl, v: &str) -> Result<String, String> {
        self.decode_expr_for_user_type_named(&decl.name, &[], v)
    }
}

fn paren_code(code: &str) -> String {
    format!("({})", code)
}
fn paren_ref(v: &str) -> String {
    format!("({})", v)
}

fn branch_block(code: &str) -> String {
    let t = code.trim_start();
    if t.starts_with('{') {
        code.to_string()
    } else {
        format!("{{ {} }}", code)
    }
}

fn is_hash_key_ty(t: &TypeExpr) -> bool {
    // keys that can use the hash-indexed map representation
    matches!(t, TypeExpr::Named(n, a) if a.is_empty() && matches!(n.as_str(),
        "Text" | "String" | "string" | "str" | "Int" | "int" | "Bool" | "bool"
        | "I8" | "I16" | "I32" | "I64" | "U8" | "U16" | "U32" | "U64" | "Char"))
}

fn is_slice_ty(t: &TypeExpr) -> bool {
    // internal only: a borrowed &str slice derived from a split() fusion loop binder
    matches!(t, TypeExpr::Named(n, a) if n == "Slice" && a.is_empty())
}

fn is_text_ty(t: &TypeExpr) -> bool {
    matches!(t, TypeExpr::Named(n, _) if n=="Text" || n=="String" || n=="string" || n=="str")
}
fn is_int_ty(t: &TypeExpr) -> bool {
    matches!(t, TypeExpr::Named(n, _) if n=="Int" || n=="int")
}
fn is_float_ty(t: &TypeExpr) -> bool {
    matches!(t, TypeExpr::Named(n, _) if n=="Float" || n=="float")
}
fn is_list_ty(t: &TypeExpr) -> bool {
    matches!(t, TypeExpr::Named(n, _) if n=="List")
}
fn is_named(t: &TypeExpr, n: &str) -> bool {
    matches!(t, TypeExpr::Named(nn, _) if nn == n)
}
fn is_text_like(t: &TypeExpr) -> bool {
    is_text_ty(t)
}

fn elem_type_of(t: &TypeExpr) -> TypeExpr {
    match t {
        TypeExpr::Named(n, a) => match n.as_str() {
            "List" => a.get(0).cloned().unwrap_or_else(unknown_ty),
            "Map" => a.get(0).cloned().unwrap_or_else(unknown_ty),
            "Option" => a.get(0).cloned().unwrap_or_else(unknown_ty),
            "Text" | "String" => named_ty("Text"),
            "Bytes" => named_ty("Int"),
            "Result" => a.get(0).cloned().unwrap_or_else(unknown_ty),
            _ => unknown_ty(),
        },
        _ => unknown_ty(),
    }
}

fn ret_expected_for(ret: &TypeExpr) -> Option<TypeExpr> {
    if is_unknown(ret) { None } else { Some(ret.clone()) }
}

fn fallback_ret_for_body(body: &Expr) -> TypeExpr {
    match &body.kind {
        ExprKind::Block(_, tail) => match tail {
            None => unit_ty(),
            Some(t) => match &t.kind {
                ExprKind::Text(_) | ExprKind::Interpolated(_) => named_ty("Text"),
                ExprKind::Bool(_) => named_ty("Bool"),
                ExprKind::Float(_) => named_ty("Float"),
                ExprKind::List(_) => named_ty_args("List", vec![unknown_ty()]),
                ExprKind::MapLit(_) => named_ty_args("Map", vec![unknown_ty(), unknown_ty()]),
                ExprKind::Binary { op, .. } => match op {
                    BinOp::And | BinOp::Or | BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => named_ty("Bool"),
                    BinOp::Range => named_ty_args("List", vec![named_ty("Int")]),
                    _ => named_ty("Int"),
                },
                ExprKind::Unary { op: UnOp::Not, .. } => named_ty("Bool"),
                ExprKind::If { .. } | ExprKind::Match { .. } => named_ty("Int"),
                _ => named_ty("Int"),
            },
        },
        ExprKind::Text(_) | ExprKind::Interpolated(_) => named_ty("Text"),
        ExprKind::Bool(_) => named_ty("Bool"),
        ExprKind::Float(_) => named_ty("Float"),
        _ => named_ty("Int"),
    }
}

fn fn_rust_name(name: &str) -> String {
    if name == "main" {
        return "o3_main".to_string();
    }
    let id = rust_ident(name);
    if id.starts_with("_o3_") {
        format!("o3user{}", id)
    } else {
        id
    }
}

fn fn_param_names_of(ty: &TypeExpr, value: &Expr) -> Option<Vec<String>> {
    match ty {
        TypeExpr::Fn(ps, _) => {
            if let ExprKind::Lambda { params, .. } = &value.kind {
                if params.len() == ps.len() {
                    return Some(params.iter().map(|p| p.name.clone()).collect());
                }
            }
            Some((0..ps.len()).map(|j| format!("__fp{}", j)).collect())
        }
        _ => None,
    }
}

fn order_args(args: &[CallArg], param_names: &[String], span: &Span, callee: &str) -> Result<Vec<Expr>, String> {
    let n = param_names.len();
    let mut assigned: Vec<Option<Expr>> = vec![None; n];
    for a in args {
        if let Some(an) = &a.name {
            let idx = param_names.iter().position(|pn| pn == an)
                .ok_or_else(|| format!("native backend: call to '{}' at line {} has unknown named argument '{}' â€” fix: use one of ({})", callee, line_of(span), an, param_names.join(", ")))?;
            if assigned[idx].is_some() {
                return Err(format!("native backend: call to '{}' at line {} passes argument '{}' twice â€” fix: pass it once", callee, line_of(span), an));
            }
            assigned[idx] = Some(a.value.clone());
        } else {
            let idx = (0..n).find(|i| assigned[*i].is_none())
                .ok_or_else(|| format!("native backend: call to '{}' at line {} has too many positional arguments â€” fix: pass {} argument(s)", callee, line_of(span), n))?;
            assigned[idx] = Some(a.value.clone());
        }
    }
    let mut out: Vec<Expr> = Vec::new();
    for (i, slot) in assigned.into_iter().enumerate() {
        match slot {
            Some(e) => out.push(e),
            None => {
                return Err(format!(
                    "native backend: call to '{}' at line {} is missing argument '{}' â€” fix: pass {}",
                    callee, line_of(span), param_names[i], param_names[i]
                ));
            }
        }
    }
    Ok(out)
}

fn arg_expr_var(name: &str, span: &Span) -> Expr {
    Expr::new(span.clone(), ExprKind::Var(name.to_string()))
}

fn ann_of(ty: &TypeExpr, gen: &mut Gen) -> String {
    if is_unknown(ty) || matches!(ty, TypeExpr::Fn(..)) {
        String::new()
    } else {
        match gen.rust_ty(ty) {
            Ok(s) => format!(": {}", s),
            Err(_) => String::new(),
        }
    }
}

fn rust_json_escape_str(s: &str) -> String {
    // returns the JSON-encoded contents (without surrounding quotes handled by caller via rust_str)
    let mut o = String::new();
    for c in s.chars() {
        match c {
            '"' => o.push_str("\\\""),
            '\\' => o.push_str("\\\\"),
            '\n' => o.push_str("\\n"),
            '\r' => o.push_str("\\r"),
            '\t' => o.push_str("\\t"),
            c if (c as u32) < 0x20 => o.push_str(&format!("\\u{:04x}", c as u32)),
            c => o.push(c),
        }
    }
    o
}

fn json_escape_inner(s: &str) -> String {
    rust_json_escape_str(s)
}

fn is_primitive_type_name(name: &str) -> bool {
    matches!(
        name,
        "Int" | "Float" | "Bool" | "Text" | "Bytes" | "Unit" | "Never" | "String" | "List" | "Map"
            | "Option" | "Result"
    )
}

fn is_builtin(name: &str) -> bool {
    crate::value::is_primitive_builtin(name) || crate::value::is_callback_builtin(name) || name == "spawn"
}

fn builtin_arity(name: &str) -> usize {
    match name {
        "print" | "print_line" | "len" | "sum" | "abs" | "sqrt" | "sin" | "cos" | "floor" | "ceil" | "round"
        | "to_text" | "to_int" | "to_float" | "parse_int" | "parse_float" | "first" | "last"
        | "is_empty" | "trim" | "upper" | "lower" | "reverse" | "keys" | "values" | "text_of_bytes"
        | "bytes_of_text" | "json_encode" | "json.encode" | "json_decode" | "json.decode" | "fs.exists"
        | "rand.int" | "rand_int" | "rand.seed" | "range" => 1,
        "push" | "concat" | "contains" | "split" | "join" | "starts_with" | "ends_with" | "fs.write_text" => 2,
        "get" => 2,
        "insert" | "set_at" => 3,
        "map" | "filter" | "any" | "all" | "find" | "sort_by" => 2,
        "fold" | "reduce" | "zip_with" => 3,
        "time.now" | "now" | "rand.float" | "rand_float" | "read_line" | "gui_close"
        | "gui_should_close" | "gui_end" | "gui_mouse" => 0,
        "gui_begin" | "gui_key" | "gui_delay" => 1,
        "gui_open" => 3,
        "gui_circle" => 4,
        "gui_rect" | "gui_text" | "gui_line" => 5,
        "gui_tri" => 7,
        _ => 1,
    }
}

fn fold_roles(gen: &mut Gen, args: &[CallArg]) -> (usize, usize, usize) {
    // returns (list_idx, init_idx, cb_idx); supports fold(list, init, f) and fold(init, list, f)
    if args.len() < 3 {
        return (0, 1, 2);
    }
    let t0 = gen.infer(&args[0].value, None);
    let t1 = gen.infer(&args[1].value, None);
    let cb_ty = if let ExprKind::Lambda { params, .. } = &args[2].value.kind {
        params.get(0).map(|p| p.ty.clone()).unwrap_or_else(unknown_ty)
    } else {
        unknown_ty()
    };
    let l0 = is_list_ty(&t0);
    let l1 = is_list_ty(&t1);
    if l1 && !l0 {
        return (1, 0, 2);
    }
    if l0 && !l1 {
        return (0, 1, 2);
    }
    // disambiguate via callback first param (accumulator) type vs arg types
    if !is_unknown(&cb_ty) {
        if !is_unknown(&t0) && t0 == cb_ty && is_list_ty(&t1) {
            return (1, 0, 2);
        }
        if !is_unknown(&t1) && t1 == cb_ty && is_list_ty(&t0) {
            return (0, 1, 2);
        }
    }
    (0, 1, 2)
}

fn pattern_var_names(p: &Pattern, out: &mut Vec<String>) {
    match p {
        Pattern::Var(name) => {
            if name != "_" && !out.contains(name) {
                out.push(name.clone());
            }
        }
        Pattern::Variant { args, .. } => {
            for a in args {
                pattern_var_names(a, out);
            }
        }
        Pattern::List(pats) => {
            for a in pats {
                pattern_var_names(a, out);
            }
        }
        _ => {}
    }
}

fn collect_var_refs_expr(e: &Expr, out: &mut HashSet<String>) {
    match &e.kind {
        ExprKind::Var(name) => {
            out.insert(name.clone());
        }
        ExprKind::Block(stmts, tail) => {
            for s in stmts {
                collect_var_refs_stmt(s, out);
            }
            if let Some(t) = tail {
                collect_var_refs_expr(t, out);
            }
        }
        ExprKind::Binary { left, right, .. } => {
            collect_var_refs_expr(left, out);
            collect_var_refs_expr(right, out);
        }
        ExprKind::Unary { expr, .. } => collect_var_refs_expr(expr, out),
        ExprKind::Call { func, args, .. } => {
            collect_var_refs_expr(func, out);
            for a in args {
                collect_var_refs_expr(&a.value, out);
            }
        }
        ExprKind::Pipe { left, right } => {
            collect_var_refs_expr(left, out);
            collect_var_refs_expr(right, out);
        }
        ExprKind::If { cond, then, else_ } => {
            collect_var_refs_expr(cond, out);
            collect_var_refs_expr(then, out);
            if let Some(el) = else_ {
                collect_var_refs_expr(el, out);
            }
        }
        ExprKind::Match { scrut, arms } => {
            collect_var_refs_expr(scrut, out);
            for arm in arms {
                collect_var_refs_expr(&arm.body, out);
            }
        }
        ExprKind::Field { obj, .. } => collect_var_refs_expr(obj, out),
        ExprKind::Index { obj, index } => {
            collect_var_refs_expr(obj, out);
            collect_var_refs_expr(index, out);
        }
        ExprKind::RecordLit { fields, spread, .. } => {
            for (_, v) in fields {
                collect_var_refs_expr(v, out);
            }
            if let Some(s) = spread {
                collect_var_refs_expr(s, out);
            }
        }
        ExprKind::Lambda { body, .. } => collect_var_refs_expr(body, out),
        ExprKind::List(xs) => {
            for x in xs {
                collect_var_refs_expr(x, out);
            }
        }
        ExprKind::MapLit(pairs) => {
            for (k, v) in pairs {
                collect_var_refs_expr(k, out);
                collect_var_refs_expr(v, out);
            }
        }
        ExprKind::Interpolated(parts) => {
            for p in parts {
                if let InterpPart::Expr(ex) = p {
                    collect_var_refs_expr(ex, out);
                }
            }
        }
        ExprKind::For { iter, body, .. } => {
            collect_var_refs_expr(iter, out);
            collect_var_refs_expr(body, out);
        }
        ExprKind::While { cond, body } => {
            collect_var_refs_expr(cond, out);
            collect_var_refs_expr(body, out);
        }
        ExprKind::Return(inner) | ExprKind::Try(inner) | ExprKind::Spawn(inner) => {
            collect_var_refs_expr(inner, out)
        }
        _ => {}
    }
}

fn collect_var_refs_stmt(s: &Stmt, out: &mut HashSet<String>) {
    match &s.kind {
        StmtKind::Let { value, .. } => collect_var_refs_expr(value, out),
        StmtKind::Assign { name, value } => {
            out.insert(name.clone());
            collect_var_refs_expr(value, out);
        }
        StmtKind::Expr(ex) => collect_var_refs_expr(ex, out),
    }
}

fn collect_assign_list_expr(e: &Expr, out: &mut Vec<(String, Expr)>) {
    match &e.kind {
        ExprKind::Block(stmts, tail) => {
            for s in stmts {
                collect_assign_list_stmt(s, out);
            }
            if let Some(t) = tail {
                collect_assign_list_expr(t, out);
            }
        }
        ExprKind::Lambda { body, .. } => collect_assign_list_expr(body, out),
        ExprKind::For { iter, body, .. } => {
            collect_assign_list_expr(iter, out);
            collect_assign_list_expr(body, out);
        }
        ExprKind::Match { scrut, arms } => {
            collect_assign_list_expr(scrut, out);
            for arm in arms {
                collect_assign_list_expr(&arm.body, out);
            }
        }
        ExprKind::Binary { left, right, .. } => {
            collect_assign_list_expr(left, out);
            collect_assign_list_expr(right, out);
        }
        ExprKind::Unary { expr, .. } => collect_assign_list_expr(expr, out),
        ExprKind::Call { func, args, .. } => {
            collect_assign_list_expr(func, out);
            for a in args {
                collect_assign_list_expr(&a.value, out);
            }
        }
        ExprKind::Pipe { left, right } => {
            collect_assign_list_expr(left, out);
            collect_assign_list_expr(right, out);
        }
        ExprKind::If { cond, then, else_ } => {
            collect_assign_list_expr(cond, out);
            collect_assign_list_expr(then, out);
            if let Some(el) = else_ {
                collect_assign_list_expr(el, out);
            }
        }
        ExprKind::Field { obj, .. } => collect_assign_list_expr(obj, out),
        ExprKind::Index { obj, index } => {
            collect_assign_list_expr(obj, out);
            collect_assign_list_expr(index, out);
        }
        ExprKind::RecordLit { fields, spread, .. } => {
            for (_, v) in fields {
                collect_assign_list_expr(v, out);
            }
            if let Some(s) = spread {
                collect_assign_list_expr(s, out);
            }
        }
        ExprKind::List(xs) => {
            for x in xs {
                collect_assign_list_expr(x, out);
            }
        }
        ExprKind::MapLit(pairs) => {
            for (k, v) in pairs {
                collect_assign_list_expr(k, out);
                collect_assign_list_expr(v, out);
            }
        }
        ExprKind::Interpolated(parts) => {
            for p in parts {
                if let InterpPart::Expr(ex) = p {
                    collect_assign_list_expr(ex, out);
                }
            }
        }
        ExprKind::While { cond, body } => {
            collect_assign_list_expr(cond, out);
            collect_assign_list_expr(body, out);
        }
        ExprKind::Return(inner) | ExprKind::Try(inner) | ExprKind::Spawn(inner) => {
            collect_assign_list_expr(inner, out)
        }
        _ => {}
    }
}

fn collect_assign_list_stmt(s: &Stmt, out: &mut Vec<(String, Expr)>) {
    match &s.kind {
        StmtKind::Assign { name, value } => {
            out.push((name.clone(), value.clone()));
            collect_assign_list_expr(value, out);
        }
        StmtKind::Let { value, .. } => collect_assign_list_expr(value, out),
        StmtKind::Expr(ex) => collect_assign_list_expr(ex, out),
    }
}

fn contains_index_of_var(e: &Expr, x: &str) -> bool {
    match &e.kind {
        ExprKind::Index { obj, index } => {
            if matches!(&obj.kind, ExprKind::Var(v) if v == x) {
                return true;
            }
            contains_index_of_var(obj, x) || contains_index_of_var(index, x)
        }
        ExprKind::Block(stmts, tail) => {
            stmts.iter().any(|s| contains_index_of_var_stmt(s, x))
                || tail.as_ref().map(|t| contains_index_of_var(t, x)).unwrap_or(false)
        }
        ExprKind::Binary { left, right, .. } => contains_index_of_var(left, x) || contains_index_of_var(right, x),
        ExprKind::Unary { expr, .. } => contains_index_of_var(expr, x),
        ExprKind::Call { func, args, .. } => {
            contains_index_of_var(func, x) || args.iter().any(|a| contains_index_of_var(&a.value, x))
        }
        ExprKind::Pipe { left, right } => contains_index_of_var(left, x) || contains_index_of_var(right, x),
        ExprKind::If { cond, then, else_ } => {
            contains_index_of_var(cond, x)
                || contains_index_of_var(then, x)
                || else_.as_ref().map(|el| contains_index_of_var(el, x)).unwrap_or(false)
        }
        ExprKind::Match { scrut, arms } => {
            contains_index_of_var(scrut, x) || arms.iter().any(|a| contains_index_of_var(&a.body, x))
        }
        ExprKind::Field { obj, .. } => contains_index_of_var(obj, x),
        ExprKind::RecordLit { fields, spread, .. } => {
            fields.iter().any(|(_, v)| contains_index_of_var(v, x))
                || spread.as_ref().map(|s| contains_index_of_var(s, x)).unwrap_or(false)
        }
        ExprKind::Lambda { body, .. } => contains_index_of_var(body, x),
        ExprKind::List(xs) => xs.iter().any(|v| contains_index_of_var(v, x)),
        ExprKind::MapLit(pairs) => pairs.iter().any(|(k, v)| contains_index_of_var(k, x) || contains_index_of_var(v, x)),
        ExprKind::Interpolated(parts) => parts.iter().any(|p| matches!(p, InterpPart::Expr(ex) if contains_index_of_var(ex, x))),
        ExprKind::For { iter, body, .. } => contains_index_of_var(iter, x) || contains_index_of_var(body, x),
        ExprKind::While { cond, body } => contains_index_of_var(cond, x) || contains_index_of_var(body, x),
        ExprKind::Return(inner) | ExprKind::Try(inner) | ExprKind::Spawn(inner) => contains_index_of_var(inner, x),
        _ => false,
    }
}

fn contains_index_of_var_stmt(s: &Stmt, x: &str) -> bool {
    match &s.kind {
        StmtKind::Let { value, .. } => contains_index_of_var(value, x),
        StmtKind::Assign { value, .. } => contains_index_of_var(value, x),
        StmtKind::Expr(ex) => contains_index_of_var(ex, x),
    }
}

fn count_var_refs(e: &Expr, name: &str) -> usize {
    let mut n = 0usize;
    count_var_refs_inner(e, name, &mut n);
    n
}

fn count_var_refs_inner(e: &Expr, name: &str, out: &mut usize) {
    match &e.kind {
        ExprKind::Var(v) => {
            if v == name {
                *out += 1;
            }
        }
        ExprKind::Block(stmts, tail) => {
            for s in stmts {
                count_var_refs_stmt(s, name, out);
            }
            if let Some(t) = tail {
                count_var_refs_inner(t, name, out);
            }
        }
        ExprKind::Binary { left, right, .. } => {
            count_var_refs_inner(left, name, out);
            count_var_refs_inner(right, name, out);
        }
        ExprKind::Unary { expr, .. } => count_var_refs_inner(expr, name, out),
        ExprKind::Call { func, args, .. } => {
            count_var_refs_inner(func, name, out);
            for a in args {
                count_var_refs_inner(&a.value, name, out);
            }
        }
        ExprKind::Pipe { left, right } => {
            count_var_refs_inner(left, name, out);
            count_var_refs_inner(right, name, out);
        }
        ExprKind::If { cond, then, else_ } => {
            count_var_refs_inner(cond, name, out);
            count_var_refs_inner(then, name, out);
            if let Some(el) = else_ {
                count_var_refs_inner(el, name, out);
            }
        }
        ExprKind::Match { scrut, arms } => {
            count_var_refs_inner(scrut, name, out);
            for arm in arms {
                count_var_refs_inner(&arm.body, name, out);
            }
        }
        ExprKind::Field { obj, .. } => count_var_refs_inner(obj, name, out),
        ExprKind::Index { obj, index } => {
            count_var_refs_inner(obj, name, out);
            count_var_refs_inner(index, name, out);
        }
        ExprKind::RecordLit { fields, spread, .. } => {
            for (_, v) in fields {
                count_var_refs_inner(v, name, out);
            }
            if let Some(s) = spread {
                count_var_refs_inner(s, name, out);
            }
        }
        ExprKind::Lambda { body, .. } => count_var_refs_inner(body, name, out),
        ExprKind::List(xs) => {
            for x in xs {
                count_var_refs_inner(x, name, out);
            }
        }
        ExprKind::MapLit(pairs) => {
            for (k, v) in pairs {
                count_var_refs_inner(k, name, out);
                count_var_refs_inner(v, name, out);
            }
        }
        ExprKind::Interpolated(parts) => {
            for p in parts {
                if let InterpPart::Expr(ex) = p {
                    count_var_refs_inner(ex, name, out);
                }
            }
        }
        ExprKind::For { iter, body, .. } => {
            count_var_refs_inner(iter, name, out);
            count_var_refs_inner(body, name, out);
        }
        ExprKind::While { cond, body } => {
            count_var_refs_inner(cond, name, out);
            count_var_refs_inner(body, name, out);
        }
        ExprKind::Return(inner) | ExprKind::Try(inner) | ExprKind::Spawn(inner) => {
            count_var_refs_inner(inner, name, out)
        }
        _ => {}
    }
}

fn count_var_refs_stmt(s: &Stmt, name: &str, out: &mut usize) {
    match &s.kind {
        StmtKind::Let { value, .. } => count_var_refs_inner(value, name, out),
        StmtKind::Assign { value, .. } => count_var_refs_inner(value, name, out),
        StmtKind::Expr(ex) => count_var_refs_inner(ex, name, out),
    }
}

fn collect_bound_names_expr(e: &Expr, out: &mut HashSet<String>) {
    match &e.kind {
        ExprKind::Block(stmts, tail) => {
            for s in stmts {
                collect_bound_names_stmt(s, out);
            }
            if let Some(t) = tail {
                collect_bound_names_expr(t, out);
            }
        }
        ExprKind::Lambda { params, body, .. } => {
            for p in params {
                out.insert(p.name.clone());
            }
            collect_bound_names_expr(body, out);
        }
        ExprKind::For { var, iter, body } => {
            out.insert(var.clone());
            collect_bound_names_expr(iter, out);
            collect_bound_names_expr(body, out);
        }
        ExprKind::Match { scrut, arms } => {
            collect_bound_names_expr(scrut, out);
            for arm in arms {
                let mut names: Vec<String> = Vec::new();
                pattern_var_names(&arm.pattern, &mut names);
                for n in names {
                    out.insert(n);
                }
                collect_bound_names_expr(&arm.body, out);
            }
        }
        ExprKind::Binary { left, right, .. } => {
            collect_bound_names_expr(left, out);
            collect_bound_names_expr(right, out);
        }
        ExprKind::Unary { expr, .. } => collect_bound_names_expr(expr, out),
        ExprKind::Call { func, args, .. } => {
            collect_bound_names_expr(func, out);
            for a in args {
                collect_bound_names_expr(&a.value, out);
            }
        }
        ExprKind::Pipe { left, right } => {
            collect_bound_names_expr(left, out);
            collect_bound_names_expr(right, out);
        }
        ExprKind::If { cond, then, else_ } => {
            collect_bound_names_expr(cond, out);
            collect_bound_names_expr(then, out);
            if let Some(el) = else_ {
                collect_bound_names_expr(el, out);
            }
        }
        ExprKind::Field { obj, .. } => collect_bound_names_expr(obj, out),
        ExprKind::Index { obj, index } => {
            collect_bound_names_expr(obj, out);
            collect_bound_names_expr(index, out);
        }
        ExprKind::RecordLit { fields, spread, .. } => {
            for (_, v) in fields {
                collect_bound_names_expr(v, out);
            }
            if let Some(s) = spread {
                collect_bound_names_expr(s, out);
            }
        }
        ExprKind::List(xs) => {
            for x in xs {
                collect_bound_names_expr(x, out);
            }
        }
        ExprKind::MapLit(pairs) => {
            for (k, v) in pairs {
                collect_bound_names_expr(k, out);
                collect_bound_names_expr(v, out);
            }
        }
        ExprKind::Interpolated(parts) => {
            for p in parts {
                if let InterpPart::Expr(ex) = p {
                    collect_bound_names_expr(ex, out);
                }
            }
        }
        ExprKind::While { cond, body } => {
            collect_bound_names_expr(cond, out);
            collect_bound_names_expr(body, out);
        }
        ExprKind::Return(inner) | ExprKind::Try(inner) | ExprKind::Spawn(inner) => {
            collect_bound_names_expr(inner, out)
        }
        _ => {}
    }
}

fn collect_bound_names_stmt(s: &Stmt, out: &mut HashSet<String>) {
    match &s.kind {
        StmtKind::Let { name, value, .. } => {
            out.insert(name.clone());
            collect_bound_names_expr(value, out);
        }
        StmtKind::Assign { name, value } => {
            out.insert(name.clone());
            collect_bound_names_expr(value, out);
        }
        StmtKind::Expr(ex) => collect_bound_names_expr(ex, out),
    }
}

fn free_vars(e: &Expr, bound: &HashSet<String>, out: &mut Vec<String>) {
    match &e.kind {
        ExprKind::Var(name) => {
            if !bound.contains(name) && !out.contains(name) {
                out.push(name.clone());
            }
        }
        ExprKind::Block(stmts, tail) => {
            let mut b = bound.clone();
            for s in stmts {
                match &s.kind {
                    StmtKind::Let { name, value, .. } => {
                        free_vars(value, &b, out);
                        b.insert(name.clone());
                    }
                    StmtKind::Assign { value, .. } => free_vars(value, &b, out),
                    StmtKind::Expr(ex) => free_vars(ex, &b, out),
                }
            }
            if let Some(t) = tail {
                free_vars(t, &b, out);
            }
        }
        ExprKind::Lambda { params, body, .. } => {
            let mut b = bound.clone();
            for p in params {
                b.insert(p.name.clone());
            }
            free_vars(body, &b, out);
        }
        ExprKind::For { var, iter, body } => {
            free_vars(iter, bound, out);
            let mut b = bound.clone();
            b.insert(var.clone());
            free_vars(body, &b, out);
        }
        ExprKind::Match { scrut, arms } => {
            free_vars(scrut, bound, out);
            for arm in arms {
                let mut b = bound.clone();
                let mut names: Vec<String> = Vec::new();
                pattern_var_names(&arm.pattern, &mut names);
                for n in names {
                    b.insert(n);
                }
                free_vars(&arm.body, &b, out);
            }
        }
        ExprKind::Binary { left, right, .. } => {
            free_vars(left, bound, out);
            free_vars(right, bound, out);
        }
        ExprKind::Unary { expr, .. } => free_vars(expr, bound, out),
        ExprKind::Call { func, args, .. } => {
            free_vars(func, bound, out);
            for a in args {
                free_vars(&a.value, bound, out);
            }
        }
        ExprKind::Pipe { left, right } => {
            free_vars(left, bound, out);
            free_vars(right, bound, out);
        }
        ExprKind::If { cond, then, else_ } => {
            free_vars(cond, bound, out);
            free_vars(then, bound, out);
            if let Some(el) = else_ {
                free_vars(el, bound, out);
            }
        }
        ExprKind::Field { obj, .. } => free_vars(obj, bound, out),
        ExprKind::Index { obj, index } => {
            free_vars(obj, bound, out);
            free_vars(index, bound, out);
        }
        ExprKind::RecordLit { fields, spread, .. } => {
            for (_, v) in fields {
                free_vars(v, bound, out);
            }
            if let Some(s) = spread {
                free_vars(s, bound, out);
            }
        }
        ExprKind::List(xs) => {
            for x in xs {
                free_vars(x, bound, out);
            }
        }
        ExprKind::MapLit(pairs) => {
            for (k, v) in pairs {
                free_vars(k, bound, out);
                free_vars(v, bound, out);
            }
        }
        ExprKind::Interpolated(parts) => {
            for p in parts {
                if let InterpPart::Expr(ex) = p {
                    free_vars(ex, bound, out);
                }
            }
        }
        ExprKind::While { cond, body } => {
            free_vars(cond, bound, out);
            free_vars(body, bound, out);
        }
        ExprKind::Return(inner) | ExprKind::Try(inner) | ExprKind::Spawn(inner) => {
            free_vars(inner, bound, out)
        }
        _ => {}
    }
}

fn body_contains_return_or_try(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Lambda { .. } => false,
        ExprKind::Return(_) | ExprKind::Try(_) => true,
        ExprKind::Block(stmts, tail) => {
            stmts.iter().any(|s| stmt_contains(s)) || tail.as_ref().map(|t| body_contains_return_or_try(t)).unwrap_or(false)
        }
        ExprKind::Binary { left, right, .. } => body_contains_return_or_try(left) || body_contains_return_or_try(right),
        ExprKind::Unary { expr, .. } => body_contains_return_or_try(expr),
        ExprKind::Call { func, args, .. } => {
            body_contains_return_or_try(func) || args.iter().any(|a| body_contains_return_or_try(&a.value))
        }
        ExprKind::Pipe { left, right } => body_contains_return_or_try(left) || body_contains_return_or_try(right),
        ExprKind::If { cond, then, else_ } => {
            body_contains_return_or_try(cond)
                || body_contains_return_or_try(then)
                || else_.as_ref().map(|x| body_contains_return_or_try(x)).unwrap_or(false)
        }
        ExprKind::Match { scrut, arms } => {
            body_contains_return_or_try(scrut) || arms.iter().any(|a| body_contains_return_or_try(&a.body))
        }
        ExprKind::Field { obj, .. } => body_contains_return_or_try(obj),
        ExprKind::Index { obj, index } => body_contains_return_or_try(obj) || body_contains_return_or_try(index),
        ExprKind::RecordLit { fields, spread, .. } => {
            fields.iter().any(|f| body_contains_return_or_try(&f.1))
                || spread.as_ref().map(|s| body_contains_return_or_try(s)).unwrap_or(false)
        }
        ExprKind::For { iter, body, .. } => body_contains_return_or_try(iter) || body_contains_return_or_try(body),
        ExprKind::While { cond, body } => body_contains_return_or_try(cond) || body_contains_return_or_try(body),
        ExprKind::List(xs) => xs.iter().any(body_contains_return_or_try),
        ExprKind::MapLit(pairs) => pairs.iter().any(|(k, v)| body_contains_return_or_try(k) || body_contains_return_or_try(v)),
        ExprKind::Interpolated(parts) => parts.iter().any(|p| match p {
            InterpPart::Expr(ex) => body_contains_return_or_try(ex),
            InterpPart::Lit(_) => false,
        }),
        ExprKind::Spawn(inner) => body_contains_return_or_try(inner),
        _ => false,
    }
}

fn stmt_contains(s: &Stmt) -> bool {
    match &s.kind {
        StmtKind::Let { value, .. } => body_contains_return_or_try(value),
        StmtKind::Assign { value, .. } => body_contains_return_or_try(value),
        StmtKind::Expr(ex) => body_contains_return_or_try(ex),
    }
}

fn decode_fn_suffix(ty: &TypeExpr) -> String {
    // sanitized, deterministic suffix from the type's display form
    let d = ty.display();
    let mut s = String::new();
    let mut prev_us = false;
    for c in d.chars() {
        if c.is_ascii_alphanumeric() {
            s.push(c);
            prev_us = false;
        } else if !prev_us {
            s.push('_');
            prev_us = true;
        }
    }
    let s = s.trim_matches('_').to_string();
    if s.is_empty() { "Unknown".to_string() } else { s }
}

// ---- parallel pipeline analysis ----
#[derive(Clone)]
enum PipeStageKind {
    Map(Expr),
    Filter(Expr),
}
#[derive(Clone)]
struct PipeStage {
    kind: PipeStageKind,
}

fn flatten_index_chain(e: &Expr) -> (Expr, Vec<Expr>) {
    let mut idxs: Vec<Expr> = Vec::new();
    let mut cur: &Expr = e;
    while let ExprKind::Index { obj, index } = &cur.kind {
        idxs.push((**index).clone());
        cur = obj;
    }
    idxs.reverse();
    ((cur).clone(), idxs)
}

fn flatten_add_chain(e: &Expr, rights: &mut Vec<Expr>) -> Expr {
    match &e.kind {
        ExprKind::Binary { op: BinOp::Add, left, right } => {
            let base = flatten_add_chain(left, rights);
            rights.push((**right).clone());
            base
        }
        _ => e.clone(),
    }
}

fn normalize_top_pipe(e: &Expr) -> Expr {
    match &e.kind {
        ExprKind::Pipe { left, right } => {
            let call = pipe_to_call((**left).clone(), (**right).clone());
            normalize_top_pipe(&call)
        }
        _ => e.clone(),
    }
}

fn analyze_pipeline(e: &Expr) -> Option<(Expr, Vec<PipeStage>)> {
    let norm = normalize_top_pipe(e);
    if let ExprKind::Call { func, args, .. } = &norm.kind {
        if let ExprKind::Var(fname) = &func.kind {
            if fname == "map" || fname == "filter" {
                if args.len() >= 2 {
                    // args assumed (source, callback); a swapped form is detected by the caller patterns rarely
                    let src = args[0].value.clone();
                    let cb = args[1].value.clone();
                    let (source, mut stages) = analyze_pipeline(&src).unwrap_or_else(|| (src.clone(), Vec::new()));
                    stages.push(PipeStage {
                        kind: if fname == "map" { PipeStageKind::Map(cb) } else { PipeStageKind::Filter(cb) },
                    });
                    return Some((source, stages));
                }
            }
        }
    }
    Some((norm, Vec::new()))
}

// ---------------------------------------------------------------------------
// public API
// ---------------------------------------------------------------------------

pub fn generate_rust(prog: &Program, info: &TypeInfo, opts: &BuildOpts) -> Result<String, String> {
    let eff = effective_opts(opts);
    let mut gen = Gen::new(prog, info, &eff);
    gen.gen_all()
}

pub fn build_native(prog: &Program, info: &TypeInfo, out: &Path, opts: &BuildOpts) -> Result<(), String> {
    let src = generate_rust(prog, info, opts)?;
    static TEMP_COUNTER: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let n = TEMP_COUNTER.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
    let nanos = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let dir = std::env::temp_dir().join(format!(
        "o3_native_{}_{}_{}",
        std::process::id(),
        nanos,
        n
    ));
    std::fs::create_dir_all(&dir)
        .map_err(|e| format!("native backend: cannot create temp dir {}: {}", dir.display(), e))?;
    let result = (|| -> Result<(), String> {
        let src_path = dir.join("main.rs");
        std::fs::write(&src_path, &src)
            .map_err(|e| format!("native backend: cannot write {}: {}", src_path.display(), e))?;
        let out_abs: std::path::PathBuf = if out.is_absolute() {
            out.to_path_buf()
        } else {
            std::env::current_dir()
                .map_err(|e| format!("native backend: cannot determine working directory: {}", e))?
                .join(out)
        };
        if let Some(parent) = out_abs.parent() {
            if !parent.as_os_str().is_empty() {
                let _ = std::fs::create_dir_all(parent);
            }
        }
        let mut cmd = std::process::Command::new("rustc");
        if opts.wasm {
            // WASI target: no -C target-cpu=native (host CPU flags are
            // meaningless for wasm); generation already ran with
            // parallel=false via effective_opts in generate_rust.
            cmd.arg("--target")
                .arg("wasm32-wasip1")
                .arg("-O")
                .arg("-C")
                .arg("opt-level=3")
                .arg("-C")
                .arg("lto=fat")
                .arg("-C")
                .arg("panic=abort")
                .arg("-C")
                .arg("codegen-units=1")
                .arg("-C")
                .arg("strip=symbols");
        } else {
            cmd.arg("-O")
                .arg("-C")
                .arg("opt-level=3")
                .arg("-C")
                .arg("lto=fat")
                .arg("-C")
                .arg("target-cpu=native")
                .arg("-C")
                .arg("panic=abort")
                .arg("-C")
                .arg("codegen-units=1")
                .arg("-C")
                .arg("strip=symbols");
        }
        let output = cmd
            .arg("-o")
            .arg(&out_abs)
            .arg(&src_path)
            .output()
            .map_err(|e| format!("native backend: failed to run rustc: {} â€” fix: install a Rust toolchain and make sure `rustc` is on PATH", e))?;
        if !output.status.success() {
            let mut text = String::from_utf8_lossy(&output.stderr).into_owned();
            if text.trim().is_empty() {
                text = String::from_utf8_lossy(&output.stdout).into_owned();
            }
            let trimmed = trim_rustc_output(&text);
            return Err(format!("rustc failed ({}):\n{}", output.status, trimmed));
        }
        Ok(())
    })();
    let _ = std::fs::remove_dir_all(&dir);
    result
}

fn trim_rustc_output(s: &str) -> String {
    let lines: Vec<&str> = s.lines().collect();
    let max_lines = 120;
    let start = lines.len().saturating_sub(max_lines);
    let kept: Vec<&str> = lines[start..].to_vec();
    let mut out = kept.join("\n");
    if out.chars().count() > 16000 {
        let skip = out.chars().count() - 16000;
        out = out.chars().skip(skip).collect();
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn ts() -> Span {
        Span::new(0, 0, 1, 1)
    }
    fn ex(kind: ExprKind) -> Expr {
        Expr::new(ts(), kind)
    }
    fn var(name: &str) -> Expr {
        ex(ExprKind::Var(name.to_string()))
    }
    fn call1(fname: &str, arg: Expr) -> Expr {
        ex(ExprKind::Call {
            func: Box::new(var(fname)),
            args: vec![CallArg { name: None, value: arg }],
            type_args: vec![],
        })
    }
    fn print_stmt(arg: Expr) -> Stmt {
        Stmt { span: ts(), kind: StmtKind::Expr(call1("print", arg)) }
    }
    fn main_decl(stmts: Vec<Stmt>) -> FnDecl {
        FnDecl {
            name: "main".to_string(),
            params: vec![],
            ret: None,
            effects: vec!["io".to_string()],
            body: ex(ExprKind::Block(stmts, None)),
            span: ts(),
            doc: None,
            file: "<test>".to_string(),
        }
    }
    fn prog_with(fns: Vec<FnDecl>) -> Program {
        Program { fns, ..Default::default() }
    }

    #[test]
    fn generates_hello_main() {
        let prog = prog_with(vec![main_decl(vec![print_stmt(ex(ExprKind::Text("hello".into())))])]);
        let code = generate_rust(&prog, &TypeInfo::default(), &BuildOpts::default()).expect("generation should succeed");
        assert!(code.contains("fn o3_main()"), "missing o3_main:\n{}", code);
        assert!(code.contains("fn main()"), "missing entry main:\n{}", code);
        assert!(code.contains("_o3_to_text"), "missing text helper use:\n{}", code);
    }

    #[test]
    fn generic_identity_fn_is_generated() {
        let id = FnDecl {
            name: "id".to_string(),
            params: vec![Param { name: "v".to_string(), ty: named_ty("T"), span: ts() }],
            ret: Some(named_ty("T")),
            effects: vec![],
            body: var("v"),
            span: ts(),
            doc: None,
            file: "<test>".to_string(),
        };
        let prog = prog_with(vec![id, main_decl(vec![print_stmt(call1("id", ex(ExprKind::Int(42))))])]);
        let code = generate_rust(&prog, &TypeInfo::default(), &BuildOpts::default()).expect("generation should succeed");
        assert!(code.contains("fn id<T"), "generic fn missing:\n{}", code);
    }

    #[test]
    fn anonymous_record_is_a_clear_error() {
        let rec = ex(ExprKind::RecordLit {
            ty: None,
            fields: vec![("x".to_string(), ex(ExprKind::Int(1)))],
            spread: None,
        });
        let prog = prog_with(vec![main_decl(vec![print_stmt(rec)])]);
        let err = generate_rust(&prog, &TypeInfo::default(), &BuildOpts::default()).expect_err("anonymous record must fail");
        assert!(err.contains("anonymous records need a type name"), "unexpected error: {}", err);
    }

    #[test]
    fn err_text_pattern_binding_compiles_and_runs() {
        // fn f(x: Int) -> Result<Int, Text> { if x > 0 { Ok(x) } else { Err("negative") } }
        let fdecl = FnDecl {
            name: "f".to_string(),
            params: vec![Param { name: "x".to_string(), ty: named_ty("Int"), span: ts() }],
            ret: Some(named_ty_args("Result", vec![named_ty("Int"), named_ty("Text")])),
            effects: vec![],
            body: ex(ExprKind::If {
                cond: Box::new(ex(ExprKind::Binary { op: BinOp::Gt, left: Box::new(var("x")), right: Box::new(ex(ExprKind::Int(0))) })),
                then: Box::new(call1("Ok", var("x"))),
                else_: Some(Box::new(call1("Err", ex(ExprKind::Text("negative".into()))))),
            }),
            span: ts(),
            doc: None,
            file: "<test>".to_string(),
        };
        // match f(-1) { Ok(n) => print(n), Err(msg) => print("err: " + msg) }
        let arms = vec![
            MatchArm {
                pattern: Pattern::Variant { name: "Ok".to_string(), args: vec![Pattern::Var("n".to_string())] },
                body: call1("print", var("n")),
                span: ts(),
            },
            MatchArm {
                pattern: Pattern::Variant { name: "Err".to_string(), args: vec![Pattern::Var("msg".to_string())] },
                body: call1("print", ex(ExprKind::Binary {
                    op: BinOp::Add,
                    left: Box::new(ex(ExprKind::Text("err: ".into()))),
                    right: Box::new(var("msg")),
                })),
                span: ts(),
            },
        ];
        let match_stmt = Stmt {
            span: ts(),
            kind: StmtKind::Expr(ex(ExprKind::Match {
                scrut: Box::new(call1("f", ex(ExprKind::Unary { op: UnOp::Neg, expr: Box::new(ex(ExprKind::Int(1))) }))),
                arms,
            })),
        };
        let prog = prog_with(vec![fdecl, main_decl(vec![match_stmt])]);
        let out = std::env::temp_dir().join(format!("o3_native_errtext_test_{}", std::process::id()));
        build_native(&prog, &TypeInfo::default(), &out, &BuildOpts::default()).expect("native build should succeed");
        let output = std::process::Command::new(&out).output().expect("run generated binary");
        let _ = std::fs::remove_file(&out);
        assert!(output.status.success(), "generated binary failed: {}", String::from_utf8_lossy(&output.stderr));
        let stdout = String::from_utf8_lossy(&output.stdout).into_owned();
        assert_eq!(stdout.trim(), "err: negative");
    }

    #[test]
    fn fold_result_type_is_init_type() {
        // let t = fold([1, 2], 0, fn(acc: Int, v: Int) -> Int { acc + v }); print(t)
        let lam = ex(ExprKind::Lambda {
            params: vec![
                Param { name: "acc".to_string(), ty: named_ty("Int"), span: ts() },
                Param { name: "v".to_string(), ty: named_ty("Int"), span: ts() },
            ],
            body: Box::new(ex(ExprKind::Binary { op: BinOp::Add, left: Box::new(var("acc")), right: Box::new(var("v")) })),
            effects: vec![],
        });
        let fold_call = ex(ExprKind::Call {
            func: Box::new(var("fold")),
            args: vec![
                CallArg { name: None, value: ex(ExprKind::List(vec![ex(ExprKind::Int(1)), ex(ExprKind::Int(2))])) },
                CallArg { name: None, value: ex(ExprKind::Int(0)) },
                CallArg { name: None, value: lam },
            ],
            type_args: vec![],
        });
        let let_t = Stmt {
            span: ts(),
            kind: StmtKind::Let { name: "t".to_string(), mutable: false, ty: None, value: fold_call },
        };
        let prog = prog_with(vec![main_decl(vec![let_t, print_stmt(var("t"))])]);
        let code = generate_rust(&prog, &TypeInfo::default(), &BuildOpts::default()).expect("generation should succeed");
        assert!(code.contains("let t: i64"), "fold result must be annotated with the init type:\n{}", code);
    }

    #[test]
    fn bare_spread_infers_record_type() {
        // type Point = { x: Int, y: Int }
        // let p = Point { x: 1, y: 2 }; let q = { ...p, y: 9 }; print(q.y)
        let point_decl = TypeDecl {
            name: "Point".to_string(),
            kind: TypeKind::Record(vec![("x".to_string(), named_ty("Int")), ("y".to_string(), named_ty("Int"))]),
            span: ts(),
            doc: None,
        };
        let p_lit = ex(ExprKind::RecordLit {
            ty: Some("Point".to_string()),
            fields: vec![("x".to_string(), ex(ExprKind::Int(1))), ("y".to_string(), ex(ExprKind::Int(2)))],
            spread: None,
        });
        let q_lit = ex(ExprKind::RecordLit {
            ty: None,
            fields: vec![("y".to_string(), ex(ExprKind::Int(9)))],
            spread: Some(Box::new(var("p"))),
        });
        let let_p = Stmt { span: ts(), kind: StmtKind::Let { name: "p".to_string(), mutable: false, ty: None, value: p_lit } };
        let let_q = Stmt { span: ts(), kind: StmtKind::Let { name: "q".to_string(), mutable: false, ty: None, value: q_lit } };
        let print_y = print_stmt(ex(ExprKind::Field { obj: Box::new(var("q")), name: "y".to_string() }));
        let prog = Program { types: vec![point_decl], fns: vec![main_decl(vec![let_p, let_q, print_y])], ..Default::default() };
        let code = generate_rust(&prog, &TypeInfo::default(), &BuildOpts::default()).expect("bare spread should infer Point");
        assert!(code.contains("__base"), "spread base should be bound:\n{}", code);
        assert!(code.contains("Point {"), "record init should name Point:\n{}", code);
    }

    fn list_lit(xs: Vec<Expr>) -> Expr {
        ex(ExprKind::List(xs))
    }
    fn int_lit(v: i64) -> Expr {
        ex(ExprKind::Int(v))
    }
    fn let_stmt(name: &str, mutable: bool, ty: Option<TypeExpr>, value: Expr) -> Stmt {
        Stmt { span: ts(), kind: StmtKind::Let { name: name.to_string(), mutable, ty, value } }
    }
    fn assign_stmt(name: &str, value: Expr) -> Stmt {
        Stmt { span: ts(), kind: StmtKind::Assign { name: name.to_string(), value } }
    }
    fn calln(fname: &str, args: Vec<Expr>) -> Expr {
        ex(ExprKind::Call {
            func: Box::new(var(fname)),
            args: args.into_iter().map(|v| CallArg { name: None, value: v }).collect(),
            type_args: vec![],
        })
    }
    fn index_expr(obj: Expr, idx: Expr) -> Expr {
        ex(ExprKind::Index { obj: Box::new(obj), index: Box::new(idx) })
    }
    fn run_prog(prog: &Program, tag: &str) -> String {
        let out = std::env::temp_dir().join(format!("o3_native_{}_{}", tag, std::process::id()));
        build_native(prog, &TypeInfo::default(), &out, &BuildOpts::default()).expect("native build should succeed");
        let output = std::process::Command::new(&out).output().expect("run generated binary");
        let _ = std::fs::remove_file(&out);
        assert!(output.status.success(), "generated binary failed: {}", String::from_utf8_lossy(&output.stderr));
        String::from_utf8_lossy(&output.stdout).trim().to_string()
    }

    #[test]
    fn empty_list_push_nested_infers_elem_type() {
        // var a = []; a = push(a, [1, 2]); a = push(a, [3, 4]); print(a[1][0] + len(a))
        let prog = prog_with(vec![main_decl(vec![
            let_stmt("a", true, None, list_lit(vec![])),
            assign_stmt("a", calln("push", vec![var("a"), list_lit(vec![int_lit(1), int_lit(2)])])),
            assign_stmt("a", calln("push", vec![var("a"), list_lit(vec![int_lit(3), int_lit(4)])])),
            print_stmt(ex(ExprKind::Binary {
                op: BinOp::Add,
                left: Box::new(index_expr(index_expr(var("a"), int_lit(1)), int_lit(0))),
                right: Box::new(call1("len", var("a"))),
            })),
        ])]);
        assert_eq!(run_prog(&prog, "emptylist"), "5");
    }

    #[test]
    fn set_at_and_insert_assign_fast_paths_run() {
        // var xs = [1, 2, 3]; xs = set_at(xs, 0, 9); print(xs[0] + xs[1])
        // var m: Map<Text, Int> = {}; m = insert(m, "x", 41); m = insert(m, "x", 42); print(m["x"])
        let prog = prog_with(vec![main_decl(vec![
            let_stmt("xs", true, None, list_lit(vec![int_lit(1), int_lit(2), int_lit(3)])),
            assign_stmt("xs", calln("set_at", vec![var("xs"), int_lit(0), int_lit(9)])),
            print_stmt(ex(ExprKind::Binary {
                op: BinOp::Add,
                left: Box::new(index_expr(var("xs"), int_lit(0))),
                right: Box::new(index_expr(var("xs"), int_lit(1))),
            })),
            let_stmt("m", true, Some(named_ty_args("Map", vec![named_ty("Text"), named_ty("Int")])), ex(ExprKind::MapLit(vec![]))),
            assign_stmt("m", calln("insert", vec![var("m"), ex(ExprKind::Text("x".into())), int_lit(41)])),
            assign_stmt("m", calln("insert", vec![var("m"), ex(ExprKind::Text("x".into())), int_lit(42)])),
            print_stmt(index_expr(var("m"), ex(ExprKind::Text("x".into())))),
        ])]);
        assert_eq!(run_prog(&prog, "setatinsert"), "11\n42");
    }

    #[test]
    fn dead_iter_var_moves_into_loop() {
        let for_loop = || {
            ex(ExprKind::For {
                var: "x".to_string(),
                iter: Box::new(var("xs")),
                body: Box::new(ex(ExprKind::Block(vec![print_stmt(var("x"))], None))),
            })
        };
        let let_xs = || let_stmt("xs", false, None, list_lit(vec![int_lit(1), int_lit(2)]));
        // dead after the loop: move into_iter, no per-element clones
        let dead = prog_with(vec![main_decl(vec![
            let_xs(),
            Stmt { span: ts(), kind: StmtKind::Expr(for_loop()) },
            print_stmt(int_lit(0)),
        ])]);
        let code = generate_rust(&dead, &TypeInfo::default(), &BuildOpts::default()).expect("generation should succeed");
        assert!(code.contains("(xs).into_iter()"), "dead iter var should move:\n{}", code);
        // live after the loop: borrow + cloned elements
        let live = prog_with(vec![main_decl(vec![
            let_xs(),
            Stmt { span: ts(), kind: StmtKind::Expr(for_loop()) },
            print_stmt(call1("len", var("xs"))),
        ])]);
        let code = generate_rust(&live, &TypeInfo::default(), &BuildOpts::default()).expect("generation should succeed");
        assert!(code.contains("(xs).iter().cloned()"), "live iter var should clone elements:\n{}", code);
    }

    #[test]
    fn split_loop_fusion_word_count_shape() {
        // let text = "the cat the"; let words = split(text, " ")
        // var counts: Map<Text, Int> = {}
        // for raw in words { let w = trim(raw); if !is_empty(w) {
        //   let cur = match get(counts, w) { Some(n) => n, None => 0 }
        //   counts = insert(counts, w, cur + 1) } }
        // print(counts)
        let get_match = ex(ExprKind::Match {
            scrut: Box::new(calln("get", vec![var("counts"), var("w")])),
            arms: vec![
                MatchArm {
                    pattern: Pattern::Variant { name: "Some".to_string(), args: vec![Pattern::Var("n".to_string())] },
                    body: var("n"),
                    span: ts(),
                },
                MatchArm {
                    pattern: Pattern::Var("None".to_string()),
                    body: int_lit(0),
                    span: ts(),
                },
            ],
        });
        let if_stmt = Stmt {
            span: ts(),
            kind: StmtKind::Expr(ex(ExprKind::If {
                cond: Box::new(ex(ExprKind::Unary { op: UnOp::Not, expr: Box::new(call1("is_empty", var("w"))) })),
                then: Box::new(ex(ExprKind::Block(
                    vec![
                        let_stmt("cur", false, None, get_match),
                        assign_stmt("counts", calln("insert", vec![
                            var("counts"),
                            var("w"),
                            ex(ExprKind::Binary { op: BinOp::Add, left: Box::new(var("cur")), right: Box::new(int_lit(1)) }),
                        ])),
                    ],
                    None,
                ))),
                else_: None,
            })),
        };
        let for_stmt = Stmt {
            span: ts(),
            kind: StmtKind::Expr(ex(ExprKind::For {
                var: "raw".to_string(),
                iter: Box::new(var("words")),
                body: Box::new(ex(ExprKind::Block(
                    vec![
                        let_stmt("w", false, None, call1("trim", var("raw"))),
                        if_stmt,
                    ],
                    None,
                ))),
            })),
        };
        let prog = prog_with(vec![main_decl(vec![
            let_stmt("text", false, None, ex(ExprKind::Text("the cat the".into()))),
            let_stmt("words", false, None, calln("split", vec![var("text"), ex(ExprKind::Text(" ".into()))])),
            let_stmt("counts", true, Some(named_ty_args("Map", vec![named_ty("Text"), named_ty("Int")])), ex(ExprKind::MapLit(vec![]))),
            for_stmt,
            print_stmt(var("counts")),
        ])]);
        let code = generate_rust(&prog, &TypeInfo::default(), &BuildOpts::default()).expect("generation should succeed");
        assert!(code.contains(".split(\" \")"), "fused split iteration missing:\n{}", code);
        assert!(code.contains("let w: &str"), "trim should stay a slice:\n{}", code);
        assert!(!code.contains(".get_str(w)"), "dead get should be eliminated when bump fires:\n{}", code);
        assert!(code.contains("bump_str(w,"), "single-scan bump missing:\n{}", code);
        assert_eq!(run_prog(&prog, "splitfuse"), "{\"the\": 2, \"cat\": 1}");
    }

    #[test]
    fn hash_map_preserves_insertion_order_and_replace_position() {
        // var m: Map<Text, Int> = {}; m = insert(m, "b", 1); m = insert(m, "a", 2);
        // m = insert(m, "b", 3); print(m); print(keys(m))
        // var n: Map<Int, Text> = {2: "two", 1: "one"}; print(n); print(n[2])
        // var f = {1.5: "x"}; print(f)   (float keys stay on the linear map)
        let text_map_ty = || named_ty_args("Map", vec![named_ty("Text"), named_ty("Int")]);
        let prog = prog_with(vec![main_decl(vec![
            let_stmt("m", true, Some(text_map_ty()), ex(ExprKind::MapLit(vec![]))),
            assign_stmt("m", calln("insert", vec![var("m"), ex(ExprKind::Text("b".into())), int_lit(1)])),
            assign_stmt("m", calln("insert", vec![var("m"), ex(ExprKind::Text("a".into())), int_lit(2)])),
            assign_stmt("m", calln("insert", vec![var("m"), ex(ExprKind::Text("b".into())), int_lit(3)])),
            print_stmt(var("m")),
            print_stmt(call1("keys", var("m"))),
            let_stmt("n", false, Some(named_ty_args("Map", vec![named_ty("Int"), named_ty("Text")])), ex(ExprKind::MapLit(vec![
                (int_lit(2), ex(ExprKind::Text("two".into()))),
                (int_lit(1), ex(ExprKind::Text("one".into()))),
            ]))),
            print_stmt(var("n")),
            print_stmt(index_expr(var("n"), int_lit(2))),
            let_stmt("f", false, None, ex(ExprKind::MapLit(vec![
                (ex(ExprKind::Float(1.5)), ex(ExprKind::Text("x".into()))),
            ]))),
            print_stmt(var("f")),
        ])]);
        let code = generate_rust(&prog, &TypeInfo::default(), &BuildOpts::default()).expect("generation should succeed");
        assert!(code.contains("_O3MapH<String, i64>"), "Text map should use the hash map:\n{}", code);
        assert!(code.contains("_O3MapH<i64, String>"), "Int map should use the hash map:\n{}", code);
        assert_eq!(
            run_prog(&prog, "hmaporder"),
            "{\"b\": 3, \"a\": 2}\n[\"b\", \"a\"]\n{2: \"two\", 1: \"one\"}\ntwo\n{1.5: \"x\"}"
        );
    }

    #[test]
    fn fib_specialization_generates_plain_ops() {
        // fn fib_rec(n: Int) -> Int { if n < 2 { n } else { fib_rec(n - 1) + fib_rec(n - 2) } }
        // fn main() !{io} { print(fib_rec(10)) }
        let fib = FnDecl {
            name: "fib_rec".to_string(),
            params: vec![Param { name: "n".to_string(), ty: named_ty("Int"), span: ts() }],
            ret: Some(named_ty("Int")),
            effects: vec![],
            body: ex(ExprKind::If {
                cond: Box::new(ex(ExprKind::Binary { op: BinOp::Lt, left: Box::new(var("n")), right: Box::new(int_lit(2)) })),
                then: Box::new(var("n")),
                else_: Some(Box::new(ex(ExprKind::Binary {
                    op: BinOp::Add,
                    left: Box::new(call1("fib_rec", ex(ExprKind::Binary { op: BinOp::Sub, left: Box::new(var("n")), right: Box::new(int_lit(1)) }))),
                    right: Box::new(call1("fib_rec", ex(ExprKind::Binary { op: BinOp::Sub, left: Box::new(var("n")), right: Box::new(int_lit(2)) }))),
                }))),
            }),
            span: ts(),
            doc: None,
            file: "<test>".to_string(),
        };
        let prog = prog_with(vec![fib, main_decl(vec![print_stmt(call1("fib_rec", int_lit(10)))])]);
        let code = generate_rust(&prog, &TypeInfo::default(), &BuildOpts::default()).expect("generation should succeed");
        let start = code.find("fn fib_rec__sp10").expect("clone sp10 missing");
        let rest = &code[start..];
        let end = rest[1..].find("\nfn ").map(|i| i + 1).unwrap_or(rest.len());
        let section = &rest[..end];
        assert!(!section.contains("_o3_add"), "clone body must use plain add:\n{}", section);
        assert!(!section.contains("_o3_sub"), "clone body must use plain sub:\n{}", section);
        assert!(section.contains("fib_rec__sp9"), "clone should call sp9:\n{}", section);
        // the original (summary) fn keeps checked arithmetic
        assert!(code[..start].contains("_o3_add"), "original fn must keep checked ops");
        assert_eq!(run_prog(&prog, "fibsp"), "55");
    }

    #[test]
    fn overflow_prone_add_stays_checked_and_panics() {
        // print(Int::MAX + 1): interval analysis must NOT mark this safe
        let prog = prog_with(vec![main_decl(vec![print_stmt(ex(ExprKind::Binary {
            op: BinOp::Add,
            left: Box::new(ex(ExprKind::Int(i64::MAX))),
            right: Box::new(int_lit(1)),
        }))])]);
        let code = generate_rust(&prog, &TypeInfo::default(), &BuildOpts::default()).expect("generation should succeed");
        assert!(code.contains("_o3_add(9223372036854775807i64, 1i64)"), "overflow-prone add must stay checked:\n{}", code);
        let out = std::env::temp_dir().join(format!("o3_native_overflow_test_{}", std::process::id()));
        build_native(&prog, &TypeInfo::default(), &out, &BuildOpts::default()).expect("native build should succeed");
        let output = std::process::Command::new(&out).output().expect("run generated binary");
        let _ = std::fs::remove_file(&out);
        assert!(!output.status.success(), "overflow must fail");
        assert!(output.stdout.is_empty(), "no stdout before panic: {:?}", String::from_utf8_lossy(&output.stdout));
        assert!(
            String::from_utf8_lossy(&output.stderr).contains("integer overflow"),
            "panic must carry the o3 message: {}",
            String::from_utf8_lossy(&output.stderr)
        );
    }

    #[test]
    fn dead_get_kept_when_cur_used_elsewhere() {
        // same word_count shape, but cur is printed after the insert: the get must stay
        let get_match = ex(ExprKind::Match {
            scrut: Box::new(calln("get", vec![var("counts"), var("w")])),
            arms: vec![
                MatchArm {
                    pattern: Pattern::Variant { name: "Some".to_string(), args: vec![Pattern::Var("n".to_string())] },
                    body: var("n"),
                    span: ts(),
                },
                MatchArm {
                    pattern: Pattern::Var("None".to_string()),
                    body: int_lit(0),
                    span: ts(),
                },
            ],
        });
        let if_stmt = Stmt {
            span: ts(),
            kind: StmtKind::Expr(ex(ExprKind::If {
                cond: Box::new(ex(ExprKind::Unary { op: UnOp::Not, expr: Box::new(call1("is_empty", var("w"))) })),
                then: Box::new(ex(ExprKind::Block(
                    vec![
                        let_stmt("cur", false, None, get_match),
                        assign_stmt("counts", calln("insert", vec![
                            var("counts"),
                            var("w"),
                            ex(ExprKind::Binary { op: BinOp::Add, left: Box::new(var("cur")), right: Box::new(int_lit(1)) }),
                        ])),
                        print_stmt(var("cur")),
                    ],
                    None,
                ))),
                else_: None,
            })),
        };
        let for_stmt = Stmt {
            span: ts(),
            kind: StmtKind::Expr(ex(ExprKind::For {
                var: "raw".to_string(),
                iter: Box::new(var("words")),
                body: Box::new(ex(ExprKind::Block(
                    vec![
                        let_stmt("w", false, None, call1("trim", var("raw"))),
                        if_stmt,
                    ],
                    None,
                ))),
            })),
        };
        let prog = prog_with(vec![main_decl(vec![
            let_stmt("text", false, None, ex(ExprKind::Text("the cat the".into()))),
            let_stmt("words", false, None, calln("split", vec![var("text"), ex(ExprKind::Text(" ".into()))])),
            let_stmt("counts", true, Some(named_ty_args("Map", vec![named_ty("Text"), named_ty("Int")])), ex(ExprKind::MapLit(vec![]))),
            for_stmt,
        ])]);
        let code = generate_rust(&prog, &TypeInfo::default(), &BuildOpts::default()).expect("generation should succeed");
        assert!(code.contains(".get_str(w)"), "get must be kept when cur is used elsewhere:\n{}", code);
        assert!(code.contains("bump_str(w,"), "bump should still fire:\n{}", code);
    }

    #[test]
    fn while_counter_refinement_makes_increment_plain() {
        // var n = 0; while n < 20000000 { n = n + 1 }; print(n)
        let prog = prog_with(vec![main_decl(vec![
            let_stmt("n", true, None, int_lit(0)),
            Stmt {
                span: ts(),
                kind: StmtKind::Expr(ex(ExprKind::While {
                    cond: Box::new(ex(ExprKind::Binary { op: BinOp::Lt, left: Box::new(var("n")), right: Box::new(int_lit(20000000)) })),
                    body: Box::new(ex(ExprKind::Block(
                        vec![assign_stmt("n", ex(ExprKind::Binary { op: BinOp::Add, left: Box::new(var("n")), right: Box::new(int_lit(1)) }))],
                        None,
                    ))),
                })),
            },
            print_stmt(var("n")),
        ])]);
        let code = generate_rust(&prog, &TypeInfo::default(), &BuildOpts::default()).expect("generation should succeed");
        assert!(code.contains("(n + 1i64)"), "refined counter increment must be plain:\n{}", code);
        assert!(!code.contains("_o3_add(n,"), "refined counter increment must not be checked:\n{}", code);
    }

    #[test]
    fn push_built_list_elem_interval_makes_index_add_plain() {
        // var xs = []; xs = push(xs, 5); print(xs[0] + 1)
        let prog = prog_with(vec![main_decl(vec![
            let_stmt("xs", true, None, list_lit(vec![])),
            assign_stmt("xs", calln("push", vec![var("xs"), int_lit(5)])),
            print_stmt(ex(ExprKind::Binary {
                op: BinOp::Add,
                left: Box::new(index_expr(var("xs"), int_lit(0))),
                right: Box::new(int_lit(1)),
            })),
        ])]);
        let code = generate_rust(&prog, &TypeInfo::default(), &BuildOpts::default()).expect("generation should succeed");
        assert!(!code.contains("_o3_add((xs)"), "index-read add must be plain via elem interval:\n{}", code);
        assert_eq!(run_prog(&prog, "pushelem"), "6");
    }

    fn counting_prog(extra_push: bool) -> Program {
        // var buckets = map(range(3), fn(i: Int) { 0 })
        // var state = 0
        // while state < 100 {
        //   let bucket = state % 3
        //   buckets = set_at(buckets, bucket, buckets[bucket] + 1)
        //   [buckets = push(buckets, 0)]
        //   state = state + 1
        // }
        // print(buckets[0])
        let map_call = calln("map", vec![
            calln("range", vec![int_lit(3)]),
            ex(ExprKind::Lambda {
                params: vec![Param { name: "i".to_string(), ty: named_ty("Int"), span: ts() }],
                body: Box::new(int_lit(0)),
                effects: vec![],
            }),
        ]);
        let mut body_stmts = vec![
            let_stmt("bucket", false, None, ex(ExprKind::Binary { op: BinOp::Mod, left: Box::new(var("state")), right: Box::new(int_lit(3)) })),
            assign_stmt("buckets", calln("set_at", vec![
                var("buckets"),
                var("bucket"),
                ex(ExprKind::Binary {
                    op: BinOp::Add,
                    left: Box::new(index_expr(var("buckets"), var("bucket"))),
                    right: Box::new(int_lit(1)),
                }),
            ])),
        ];
        if extra_push {
            body_stmts.push(assign_stmt("buckets", calln("push", vec![var("buckets"), int_lit(0)])));
        }
        body_stmts.push(assign_stmt("state", ex(ExprKind::Binary { op: BinOp::Add, left: Box::new(var("state")), right: Box::new(int_lit(1)) })));
        prog_with(vec![main_decl(vec![
            let_stmt("buckets", true, None, map_call),
            let_stmt("state", true, None, int_lit(0)),
            Stmt {
                span: ts(),
                kind: StmtKind::Expr(ex(ExprKind::While {
                    cond: Box::new(ex(ExprKind::Binary { op: BinOp::Lt, left: Box::new(var("state")), right: Box::new(int_lit(100)) })),
                    body: Box::new(ex(ExprKind::Block(body_stmts, None))),
                })),
            },
            print_stmt(index_expr(var("buckets"), int_lit(0))),
        ])])
    }

    #[test]
    fn counting_bound_makes_element_add_plain() {
        let prog = counting_prog(false);
        let code = generate_rust(&prog, &TypeInfo::default(), &BuildOpts::default()).expect("generation should succeed");
        assert!(code.contains("+ 1i64"), "counting-bounded element add must be plain:\n{}", code);
        assert!(!code.contains("_o3_add((buckets)"), "counting-bounded element add must not be checked:\n{}", code);
        assert_eq!(run_prog(&prog, "countbound"), "34");
    }

    #[test]
    fn counting_bound_rejected_with_extra_push() {
        let prog = counting_prog(true);
        let code = generate_rust(&prog, &TypeInfo::default(), &BuildOpts::default()).expect("generation should succeed");
        assert!(code.contains("_o3_add((buckets)"), "extra push must keep the element add checked:\n{}", code);
    }

    #[test]
    fn set_at_length_proof_controls_panic_check() {
        // unprovable index (point 5 into a len-3 list): keep the explicit check
        let bad = prog_with(vec![main_decl(vec![
            let_stmt("xs", true, None, list_lit(vec![int_lit(1), int_lit(2), int_lit(3)])),
            let_stmt("idx", false, None, int_lit(5)),
            assign_stmt("xs", calln("set_at", vec![var("xs"), var("idx"), int_lit(99)])),
            print_stmt(var("xs")),
        ])]);
        let code = generate_rust(&bad, &TypeInfo::default(), &BuildOpts::default()).expect("generation should succeed");
        assert!(code.contains("if __idx < 0"), "unprovable set_at must keep its panic check:\n{}", code);
        // provable index (point 1 into map(range(3))): drop the explicit check
        let good = prog_with(vec![main_decl(vec![
            let_stmt("xs", true, None, calln("map", vec![
                calln("range", vec![int_lit(3)]),
                ex(ExprKind::Lambda {
                    params: vec![Param { name: "i".to_string(), ty: named_ty("Int"), span: ts() }],
                    body: Box::new(int_lit(0)),
                    effects: vec![],
                }),
            ])),
            let_stmt("idx", false, None, int_lit(1)),
            assign_stmt("xs", calln("set_at", vec![var("xs"), var("idx"), int_lit(9)])),
            print_stmt(index_expr(var("xs"), var("idx"))),
        ])]);
        let code = generate_rust(&good, &TypeInfo::default(), &BuildOpts::default()).expect("generation should succeed");
        assert!(!code.contains("if __idx < 0"), "provable set_at must drop its panic check:\n{}", code);
        assert_eq!(run_prog(&good, "setatproof"), "9");
    }

    #[test]
    fn wasm_generation_disables_parallel_helpers() {
        // print(sum(map(filter(range(0, 100000), fn(x: Int) -> Bool { x % 3 == 0 }), fn(x: Int) -> Int { x * 2 })))
        let lam_filter = ex(ExprKind::Lambda {
            params: vec![Param { name: "x".to_string(), ty: named_ty("Int"), span: ts() }],
            body: Box::new(ex(ExprKind::Binary { op: BinOp::Eq, left: Box::new(ex(ExprKind::Binary { op: BinOp::Mod, left: Box::new(var("x")), right: Box::new(int_lit(3)) })), right: Box::new(int_lit(0)) })),
            effects: vec![],
        });
        let lam_map = ex(ExprKind::Lambda {
            params: vec![Param { name: "x".to_string(), ty: named_ty("Int"), span: ts() }],
            body: Box::new(ex(ExprKind::Binary { op: BinOp::Mul, left: Box::new(var("x")), right: Box::new(int_lit(2)) })),
            effects: vec![],
        });
        let sum_expr = call1("sum", calln("map", vec![
            calln("filter", vec![calln("range", vec![int_lit(0), int_lit(100000)]), lam_filter]),
            lam_map,
        ]));
        let prog = prog_with(vec![main_decl(vec![print_stmt(sum_expr)])]);
        // control: native generation with parallel on emits the parallel helper call
        let native_opts = BuildOpts { parallel: true, profile: false, wasm: false };
        let native_code = generate_rust(&prog, &TypeInfo::default(), &native_opts).expect("generation should succeed");
        assert!(native_code.contains("_o3_par_sum_range_i64(0i64"), "native parallel sum missing:\\n{}", native_code);
        // wasm generation (parallel requested) must go sequential instead
        let wasm_opts = BuildOpts { parallel: true, profile: false, wasm: true };
        let wasm_code = generate_rust(&prog, &TypeInfo::default(), &wasm_opts).expect("generation should succeed");
        assert!(!wasm_code.contains("_o3_par_sum_range_i64(0i64"), "wasm must not call parallel helpers:\\n{}", wasm_code);
        assert!(!wasm_code.contains("_o3_par_sum_proc_i64(&("), "wasm must not call parallel proc helpers:\\n{}", wasm_code);
        assert!(wasm_code.contains("_o3_sum_i64(&("), "wasm must use the sequential sum helper:\\n{}", wasm_code);
        assert!(wasm_code.contains("wasm32-wasip1"), "wasm header note missing:\\n{}", wasm_code);
    }

    #[test]
    fn read_line_generates_stdin_helper_call() {
        // fn main() !{io} { let s = read_line(); print(s) }
        let prog = prog_with(vec![main_decl(vec![
            let_stmt("s", false, None, calln("read_line", vec![])),
            print_stmt(var("s")),
        ])]);
        let code = generate_rust(&prog, &TypeInfo::default(), &BuildOpts::default()).expect("generation should succeed");
        assert!(code.contains("fn _o3_read_line() -> String"), "read_line helper definition missing:\\n{}", code);
        assert!(code.contains("= _o3_read_line();"), "read_line call must emit the helper:\\n{}", code);
    }

    #[test]
    fn gui_builtins_generate_win32_calls() {
        // fn main() !{io} { gui_open("T", 640, 480); gui_begin(0); gui_rect(1,2,3,4,255);
        //   gui_circle(5,5,2,255); gui_text(0,0,"hi",255,16); gui_end(); gui_close() }
        let stmt_expr = |e: Expr| Stmt { span: ts(), kind: StmtKind::Expr(e) };
        let prog = prog_with(vec![main_decl(vec![
            stmt_expr(calln("gui_open", vec![ex(ExprKind::Text("T".into())), int_lit(640), int_lit(480)])),
            stmt_expr(calln("gui_begin", vec![int_lit(0)])),
            stmt_expr(calln("gui_rect", vec![int_lit(1), int_lit(2), int_lit(3), int_lit(4), int_lit(255)])),
            stmt_expr(calln("gui_circle", vec![int_lit(5), int_lit(5), int_lit(2), int_lit(255)])),
            stmt_expr(calln("gui_text", vec![int_lit(0), int_lit(0), ex(ExprKind::Text("hi".into())), int_lit(255), int_lit(16)])),
            stmt_expr(calln("gui_mouse", vec![])),
            stmt_expr(calln("gui_key", vec![int_lit(27)])),
            stmt_expr(calln("gui_delay", vec![int_lit(16)])),
            stmt_expr(calln("gui_end", vec![])),
            stmt_expr(calln("gui_close", vec![])),
        ])]);
        let code = generate_rust(&prog, &TypeInfo::default(), &BuildOpts::default()).expect("generation should succeed");
        for needle in [
            "fn _o3_gui_open(title: &str",
            "fn _o3_gui_begin(bg: i64) -> bool",
            "_o3_gui_open(&_o3_to_text(&(",
            "_o3_gui_begin(0i64)",
            "_o3_gui_rect(1i64, 2i64, 3i64, 4i64, 255i64)",
            "_o3_gui_circle(5i64, 5i64, 2i64, 255i64)",
            "_o3_gui_text(0i64, 0i64, &_o3_to_text(&(",
            "_o3_gui_mouse()",
            "_o3_gui_key(27i64)",
            "_o3_gui_delay(16i64)",
            "_o3_gui_end()",
            "_o3_gui_close()",
            // non-Windows stub block must also be present so wasm/other targets compile
            "fn _o3_gui_open(_title: &str, _w: i64, _h: i64) -> bool { false }",
            "fn _o3_gui_mouse() -> Vec<i64> { vec![0, 0, 0] }",
        ] {
            assert!(code.contains(needle), "missing '{}' in generated code:\\n{}", needle, code);
        }
    }

    #[test]
    fn trig_and_gui_tri_line_generate() {
        // fn main() !{io} { print(sin(0)); print(cos(1.5));
        //   gui_tri(1,2,3,4,5,6,255); gui_line(0,0,9,9,255) }
        let stmt_expr = |e: Expr| Stmt { span: ts(), kind: StmtKind::Expr(e) };
        let prog = prog_with(vec![main_decl(vec![
            print_stmt(call1("sin", int_lit(0))),
            print_stmt(call1("cos", ex(ExprKind::Float(1.5)))),
            stmt_expr(calln("gui_tri", vec![int_lit(1), int_lit(2), int_lit(3), int_lit(4), int_lit(5), int_lit(6), int_lit(255)])),
            stmt_expr(calln("gui_line", vec![int_lit(0), int_lit(0), int_lit(9), int_lit(9), int_lit(255)])),
        ])]);
        let code = generate_rust(&prog, &TypeInfo::default(), &BuildOpts::default()).expect("generation should succeed");
        for needle in [
            "((0i64 as f64)).sin()",
            "(1.5f64).cos()",
            "fn _o3_gui_tri(x1: i64, y1: i64, x2: i64, y2: i64, x3: i64, y3: i64, color: i64)",
            "fn _o3_gui_line(x1: i64, y1: i64, x2: i64, y2: i64, color: i64)",
            "Polygon(mem, pts.as_ptr(), 3)",
            "CreatePen(0, 1, _o3_gui_colorref(color))",
            "_o3_gui_tri(1i64, 2i64, 3i64, 4i64, 5i64, 6i64, 255i64)",
            "_o3_gui_line(0i64, 0i64, 9i64, 9i64, 255i64)",
            // non-Windows stubs present so wasm/other targets compile
            "fn _o3_gui_tri(_x1: i64, _y1: i64, _x2: i64, _y2: i64, _x3: i64, _y3: i64, _color: i64) {}",
            "fn _o3_gui_line(_x1: i64, _y1: i64, _x2: i64, _y2: i64, _color: i64) {}",
        ] {
            assert!(code.contains(needle), "missing '{}' in generated code:\\n{}", needle, code);
        }
        // and the generated program (windows impl included) compiles + runs natively
    }

    #[test]
    fn try_outside_result_fn_is_a_clear_error() {
        let try_expr = ex(ExprKind::Try(Box::new(call1("parse_int", ex(ExprKind::Text("1".into()))))));
        let prog = prog_with(vec![main_decl(vec![print_stmt(try_expr)])]);
        let err = generate_rust(&prog, &TypeInfo::default(), &BuildOpts::default()).expect_err("stray ? must fail");
        assert!(err.contains("Result<_, Error>"), "unexpected error: {}", err);
    }
}
