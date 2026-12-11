//! Type + effect checker (inference-lite).
//!
//! Walks bodies with a scope stack, infers types for literals and common
//! forms, checks annotations, exhaustiveness, arity, and effect rows.
//! Unknown/inferred-away types degrade to `TypeExpr::Unknown` with a
//! diagnostic where the brief requires one; the checker never panics on
//! user-shaped ASTs.

use crate::ast::*;
use crate::value::{builtin_effects, is_callback_builtin, is_primitive_builtin, BUILTIN_NAMES};
use std::collections::{BTreeSet, HashMap, HashSet};

#[derive(Clone, Debug, Default)]
pub struct FnSig {
    pub params: Vec<TypeExpr>,
    pub ret: TypeExpr,
    pub effects: Vec<String>,
}

#[derive(Clone, Debug, Default)]
pub struct TypeInfo {
    pub fns: HashMap<String, FnSig>,
    pub types: HashMap<String, TypeDecl>,
    pub variants: HashMap<String, (String, VariantDecl)>,
    pub file: String,
}

pub fn analyze(p: &Program) -> (Vec<Diagnostic>, TypeInfo) {
    let mut ck = Checker::new(p);
    ck.register(p);
    ck.validate_signatures(p);
    // Pass 1 (quiet): fill inferred return types so forward calls type well.
    ck.quiet = true;
    for f in &p.fns {
        ck.check_fn(f);
    }
    ck.quiet = false;
    ck.reported_effects.clear();
    // Pass 2: real diagnostics.
    for f in &p.fns {
        ck.check_fn(f);
    }
    let info = TypeInfo {
        fns: ck.sigs.clone(),
        types: ck.types.clone(),
        variants: ck.user_variants.clone(),
        file: p.file.clone(),
    };
    (ck.diags, info)
}

pub fn check(p: &Program) -> Vec<Diagnostic> {
    analyze(p).0
}

// =====================================================================
// Helpers
// =====================================================================

const KNOWN_EFFECTS: &[&str] = &["io", "time", "rand", "net", "spawn"];
const BUILTIN_TYPES: &[&str] = &[
    "Int", "Float", "Bool", "Text", "Bytes", "I8", "I16", "I32", "I64", "U8", "U16", "U32",
    "U64", "F32", "F64", "List", "Map", "Option", "Result", "Error", "Unit", "Path", "Char",
];
const NAMESPACES: &[&str] = &["fs", "json", "time", "rand", "net"];
const BUILTIN_VARIANT_NAMES: &[&str] = &["Some", "None", "Ok", "Err", "Error", "Unit"];

fn edit_distance(a: &str, b: &str) -> usize {
    let av: Vec<char> = a.chars().collect();
    let bv: Vec<char> = b.chars().collect();
    if av.is_empty() {
        return bv.len();
    }
    if bv.is_empty() {
        return av.len();
    }
    let mut prev: Vec<usize> = (0..=bv.len()).collect();
    let mut cur: Vec<usize> = vec![0; bv.len() + 1];
    for i in 1..=av.len() {
        cur[0] = i;
        for j in 1..=bv.len() {
            let cost = if av[i - 1] == bv[j - 1] { 0 } else { 1 };
            cur[j] = (prev[j] + 1).min(cur[j - 1] + 1).min(prev[j - 1] + cost);
        }
        std::mem::swap(&mut prev, &mut cur);
    }
    prev[bv.len()]
}

/// Best suggestion for `name` among candidates: case-insensitive exact,
/// case-insensitive prefix, else Levenshtein within a small threshold.
fn suggest(name: &str, candidates: &BTreeSet<String>) -> Option<String> {
    let lower = name.to_lowercase();
    for c in candidates {
        if c.to_lowercase() == lower {
            return Some(c.clone());
        }
    }
    if lower.len() >= 3 {
        for c in candidates {
            let cl = c.to_lowercase();
            if cl.starts_with(&lower) || lower.starts_with(&cl) {
                return Some(c.clone());
            }
        }
    }
    let mut best: Option<(usize, String)> = None;
    for c in candidates {
        let d = edit_distance(&lower, &c.to_lowercase());
        let take = match &best {
            None => true,
            Some((bd, _)) => d < *bd,
        };
        if take {
            best = Some((d, c.clone()));
        }
    }
    match best {
        Some((d, c)) => {
            let threshold = if lower.chars().count() >= 7 { 3 } else { 2 };
            if d <= threshold {
                Some(c)
            } else {
                None
            }
        }
        None => None,
    }
}

fn type_alias(name: &str) -> Option<&'static str> {
    match name.to_lowercase().as_str() {
        "string" | "str" => Some("Text"),
        "boolean" => Some("Bool"),
        "integer" => Some("Int"),
        "number" => Some("Float"),
        "double" | "float64" => Some("F64"),
        "float32" => Some("F32"),
        "character" => Some("Char"),
        _ => None,
    }
}

fn named(name: &str) -> TypeExpr {
    TypeExpr::Named(name.to_string(), vec![])
}
fn named_args(name: &str, args: Vec<TypeExpr>) -> TypeExpr {
    TypeExpr::Named(name.to_string(), args)
}
fn list_of(t: TypeExpr) -> TypeExpr {
    named_args("List", vec![t])
}
fn option_of(t: TypeExpr) -> TypeExpr {
    named_args("Option", vec![t])
}
fn result_of(t: TypeExpr, e: TypeExpr) -> TypeExpr {
    named_args("Result", vec![t, e])
}
fn error_ty() -> TypeExpr {
    named("Error")
}
fn unit_ty() -> TypeExpr {
    named("Unit")
}
fn unknown() -> TypeExpr {
    TypeExpr::Unknown
}

fn is_int_family_name(n: &str) -> bool {
    matches!(n, "Int" | "I8" | "I16" | "I32" | "I64" | "U8" | "U16" | "U32" | "U64")
}
fn is_float_family_name(n: &str) -> bool {
    matches!(n, "Float" | "F32" | "F64")
}
fn is_numeric_ty(t: &TypeExpr) -> bool {
    match t {
        TypeExpr::Named(n, _) => is_int_family_name(n) || is_float_family_name(n),
        _ => false,
    }
}
fn is_int_ty(t: &TypeExpr) -> bool {
    match t {
        TypeExpr::Named(n, _) => is_int_family_name(n),
        _ => false,
    }
}
fn numeric_ok(t: &TypeExpr) -> bool {
    t.is_unknown() || is_numeric_ty(t)
}
fn is_text_ty(t: &TypeExpr) -> bool {
    t.name() == "Text"
}
fn is_bool_ty(t: &TypeExpr) -> bool {
    t.name() == "Bool"
}

/// Most general type both a and b can be checked as, if compatible.
fn unify(a: &TypeExpr, b: &TypeExpr) -> Option<TypeExpr> {
    if a.is_unknown() {
        return Some(b.clone());
    }
    if b.is_unknown() {
        return Some(a.clone());
    }
    match (a, b) {
        (TypeExpr::Named(n1, args1), TypeExpr::Named(n2, args2)) => {
            if n1 == n2 {
                let n = args1.len().max(args2.len());
                let mut out = Vec::new();
                for i in 0..n {
                    let x = args1.get(i).cloned().unwrap_or(TypeExpr::Unknown);
                    let y = args2.get(i).cloned().unwrap_or(TypeExpr::Unknown);
                    out.push(unify(&x, &y)?);
                }
                Some(TypeExpr::Named(n1.clone(), out))
            } else if is_int_family_name(n1) && is_int_family_name(n2) {
                Some(named("Int"))
            } else if is_numeric_ty(a) && is_numeric_ty(b) {
                if n1 == "F64" || n2 == "F64" {
                    Some(named("F64"))
                } else {
                    Some(named("Float"))
                }
            } else {
                None
            }
        }
        (TypeExpr::Fn(p1, r1), TypeExpr::Fn(p2, r2)) => {
            if p1.len() != p2.len() {
                return None;
            }
            let mut ps = Vec::new();
            for (x, y) in p1.iter().zip(p2.iter()) {
                ps.push(unify(x, y)?);
            }
            Some(TypeExpr::Fn(ps, Box::new(unify(r1, r2)?)))
        }
        _ => None,
    }
}

fn numeric_result(a: &TypeExpr, b: &TypeExpr) -> TypeExpr {
    if is_float_family_name(a.name()) || is_float_family_name(b.name()) {
        if a.name() == "F64" || b.name() == "F64" {
            named("F64")
        } else {
            named("Float")
        }
    } else if is_int_ty(a) && is_int_ty(b) {
        if a.name() == b.name() {
            a.clone()
        } else {
            named("Int")
        }
    } else if is_int_ty(a) {
        a.clone()
    } else if is_int_ty(b) {
        b.clone()
    } else if is_numeric_ty(a) {
        a.clone()
    } else if is_numeric_ty(b) {
        b.clone()
    } else {
        unknown()
    }
}

fn list_elem(t: &TypeExpr) -> Option<TypeExpr> {
    match t {
        TypeExpr::Named(n, args) if n == "List" => {
            Some(args.first().cloned().unwrap_or(TypeExpr::Unknown))
        }
        TypeExpr::Unknown => Some(TypeExpr::Unknown),
        _ => None,
    }
}

fn map_kv(t: &TypeExpr) -> Option<(TypeExpr, TypeExpr)> {
    match t {
        TypeExpr::Named(n, args) if n == "Map" => Some((
            args.first().cloned().unwrap_or(TypeExpr::Unknown),
            args.get(1).cloned().unwrap_or(TypeExpr::Unknown),
        )),
        _ => None,
    }
}

fn comparable_pair(a: &TypeExpr, b: &TypeExpr) -> bool {
    if a.is_unknown() || b.is_unknown() {
        return true;
    }
    if unify(a, b).is_some() {
        return true;
    }
    (is_numeric_ty(a) && is_numeric_ty(b))
        || (is_text_ty(a) && is_text_ty(b))
        || (is_bool_ty(a) && is_bool_ty(b))
}

fn is_builtin_name(name: &str) -> bool {
    BUILTIN_NAMES.contains(&name)
        || is_primitive_builtin(name)
        || is_callback_builtin(name)
}

fn collect_dotted(e: &Expr) -> Option<String> {
    match &e.kind {
        ExprKind::Var(n) => Some(n.clone()),
        ExprKind::Field { obj, name } => {
            collect_dotted(obj).map(|s| format!("{}.{}", s, name))
        }
        _ => None,
    }
}

fn dotted_root(e: &Expr) -> Option<String> {
    match &e.kind {
        ExprKind::Var(n) => Some(n.clone()),
        ExprKind::Field { obj, .. } => dotted_root(obj),
        _ => None,
    }
}

fn builtin_variant(name: &str) -> Option<(String, VariantDecl)> {
    let mk = |tyname: &str, fields: Vec<VariantField>| {
        Some((
            tyname.to_string(),
            VariantDecl {
                name: name.to_string(),
                fields,
                span: Span::default(),
            },
        ))
    };
    let pos = |ty: TypeExpr| VariantField { name: None, ty };
    match name {
        "Some" => mk("Option", vec![pos(unknown())]),
        "None" => mk("Option", vec![]),
        "Ok" => mk("Result", vec![pos(unknown())]),
        "Err" => mk("Result", vec![pos(error_ty())]),
        "Error" => mk("Error", vec![pos(named("Text"))]),
        "Unit" => mk("Unit", vec![]),
        _ => None,
    }
}

/// Concrete parameter types for the GUI builtins (used for value typing and
/// argument checking). `true` = Int, `false` = Text in the spec table below.
fn gui_arg_specs(name: &str) -> Option<&'static [(&'static str, bool)]> {
    match name {
        "gui_open" => Some(&[("Text", false), ("Int", true), ("Int", true)]),
        "gui_begin" | "gui_key" | "gui_delay" => Some(&[("Int", true)]),
        "gui_rect" => Some(&[
            ("Int", true),
            ("Int", true),
            ("Int", true),
            ("Int", true),
            ("Int", true),
        ]),
        "gui_circle" => Some(&[
            ("Int", true),
            ("Int", true),
            ("Int", true),
            ("Int", true),
        ]),
        "gui_text" => Some(&[
            ("Int", true),
            ("Int", true),
            ("Text", false),
            ("Int", true),
            ("Int", true),
        ]),
        "gui_tri" => Some(&[
            ("Int", true),
            ("Int", true),
            ("Int", true),
            ("Int", true),
            ("Int", true),
            ("Int", true),
            ("Int", true),
        ]),
        "gui_line" => Some(&[
            ("Int", true),
            ("Int", true),
            ("Int", true),
            ("Int", true),
            ("Int", true),
        ]),
        _ => None,
    }
}

fn gui_value_params(name: &str) -> Option<Vec<TypeExpr>> {
    gui_arg_specs(name).map(|specs| {
        specs
            .iter()
            .map(|(tn, _)| named(tn))
            .collect::<Vec<TypeExpr>>()
    })
}

fn builtin_arity(name: &str) -> (usize, usize) {
    match name {
        "print" | "print_line" => (0, 1),
        "len" | "sum" | "abs" | "sqrt" | "sin" | "cos" | "floor" | "ceil" | "round" | "to_text" | "to_int"
        | "to_float" | "parse_int" | "parse_float" | "first" | "last" | "is_empty" | "trim"
        | "upper" | "lower" | "reverse" | "keys" | "values" | "text_of_bytes"
        | "bytes_of_text" | "json_encode" | "json.encode" | "json.decode" | "json_decode"
        | "fs.read_text" | "fs.exists" | "rand.int" | "rand_int" | "rand.seed" | "net.get"
        | "exit" => (1, 1),
        "push" | "concat" | "contains" | "split" | "join" | "starts_with" | "ends_with"
        | "get" => (2, 2),
        "range" | "min" | "max" => (1, 2),
        "insert" | "fold" | "zip_with" | "set_at" => (3, 3),
        "fs.write_text" => (2, 2),
        "time.now" | "now" | "read_line" | "gui_close" | "gui_should_close" | "gui_end"
        | "gui_mouse" => (0, 0),
        "gui_begin" | "gui_key" | "gui_delay" => (1, 1),
        "gui_open" => (3, 3),
        "gui_circle" => (4, 4),
        "gui_rect" | "gui_text" | "gui_line" => (5, 5),
        "gui_tri" => (7, 7),
        "rand.float" | "rand_float" => (0, 1),
        "spawn" => (1, 1),
        "map" | "filter" | "reduce" | "any" | "all" | "find" | "sort_by" => (2, 2),
        _ => (0, usize::MAX),
    }
}

/// Pure result-type computation for primitive builtins (no diagnostics).
fn builtin_pure_result(name: &str, tys: &[TypeExpr]) -> TypeExpr {
    let t0 = tys.first().cloned().unwrap_or(TypeExpr::Unknown);
    let t1 = tys.get(1).cloned().unwrap_or(TypeExpr::Unknown);
    let t2 = tys.get(2).cloned().unwrap_or(TypeExpr::Unknown);
    match name {
        "print" | "print_line" | "rand.seed" | "gui_end" | "gui_rect" | "gui_circle"
        | "gui_text" | "gui_delay" | "gui_tri" | "gui_line" => unit_ty(),
        "gui_open" | "gui_close" | "gui_should_close" | "gui_begin" | "gui_key" => {
            named("Bool")
        }
        "gui_mouse" => list_of(named("Int")),
        "len" => named("Int"),
        "push" => match &t0 {
            TypeExpr::Named(n, _) if n == "List" => t0.clone(),
            _ => list_of(t1.clone()),
        },
        "set_at" => match &t0 {
            TypeExpr::Named(n, _) if n == "List" => t0.clone(),
            _ => list_of(t2.clone()),
        },
        "concat" => {
            if is_text_ty(&t0) && is_text_ty(&t1) {
                named("Text")
            } else {
                t0.clone()
            }
        }
        "range" => list_of(named("Int")),
        "sum" => match list_elem(&t0) {
            Some(e) => {
                if is_float_family_name(e.name()) {
                    named("Float")
                } else if is_int_ty(&e) {
                    named("Int")
                } else {
                    unknown()
                }
            }
            None => unknown(),
        },
        "min" | "max" => {
            if tys.len() >= 2 {
                numeric_result(&t0, &t1)
            } else {
                list_elem(&t0).unwrap_or(TypeExpr::Unknown)
            }
        }
        "abs" => {
            if is_numeric_ty(&t0) {
                t0.clone()
            } else {
                unknown()
            }
        }
        "sqrt" | "sin" | "cos" => named("Float"),
        "floor" | "ceil" | "round" => named("Int"),
        "to_text" | "trim" | "upper" | "lower" | "json_encode" | "json.encode" | "join" => {
            named("Text")
        }
        "read_line" => named("Text"),
        "to_int" => named("Int"),
        "to_float" => named("Float"),
        "parse_int" => result_of(named("Int"), error_ty()),
        "parse_float" => result_of(named("Float"), error_ty()),
        "first" | "last" => option_of(list_elem(&t0).unwrap_or(TypeExpr::Unknown)),
        "is_empty" | "contains" | "starts_with" | "ends_with" | "fs.exists" => {
            named("Bool")
        }
        "split" => list_of(named("Text")),
        "reverse" => {
            if is_text_ty(&t0) {
                named("Text")
            } else {
                t0.clone()
            }
        }
        "keys" => list_of(map_kv(&t0).map(|(k, _)| k).unwrap_or(TypeExpr::Unknown)),
        "values" => list_of(map_kv(&t0).map(|(_, v)| v).unwrap_or(TypeExpr::Unknown)),
        "get" => match &t0 {
            TypeExpr::Named(n, _) if n == "Map" => {
                option_of(map_kv(&t0).map(|(_, v)| v).unwrap_or(TypeExpr::Unknown))
            }
            TypeExpr::Named(n, _) if n == "List" => {
                option_of(list_elem(&t0).unwrap_or(TypeExpr::Unknown))
            }
            _ => option_of(unknown()),
        },
        "insert" => t0.clone(),
        "text_of_bytes" => result_of(named("Text"), error_ty()),
        "bytes_of_text" => named("Bytes"),
        "json_decode" | "json.decode" => result_of(unknown(), error_ty()),
        "fs.read_text" => result_of(named("Text"), error_ty()),
        "fs.write_text" => result_of(unit_ty(), error_ty()),
        "time.now" | "now" | "rand.int" | "rand_int" => named("Int"),
        "rand.float" | "rand_float" => named("Float"),
        "net.get" => result_of(named("Text"), error_ty()),
        "exit" => unknown(),
        _ => unknown(),
    }
}

// =====================================================================
// Checker
// =====================================================================

#[derive(Clone)]
struct Binding {
    ty: TypeExpr,
    mutable: bool,
}

struct EffCtx {
    fn_name: String,
    declared: Vec<String>,
    id: usize,
}

#[derive(Clone, PartialEq)]
enum Cover {
    Wildcard,
    Variant(String),
    BoolLit(bool),
    Other,
}

enum CalleeKind {
    UserFn(String),
    Builtin(String),
    VariantCtor(String),
    FnType(TypeExpr),
    Unknown,
}

struct Checker {
    prog_file: String,
    file: String,
    types: HashMap<String, TypeDecl>,
    user_variants: HashMap<String, (String, VariantDecl)>,
    fns: HashMap<String, FnDecl>,
    sigs: HashMap<String, FnSig>,
    diags: Vec<Diagnostic>,
    scopes: Vec<HashMap<String, Binding>>,
    effs: Vec<EffCtx>,
    cur_ret: Option<TypeExpr>,
    quiet: bool,
    depth: usize,
    reported_effects: HashSet<(usize, String)>,
    next_ctx: usize,
}

impl Checker {
    fn new(p: &Program) -> Self {
        Self {
            prog_file: p.file.clone(),
            file: p.file.clone(),
            types: HashMap::new(),
            user_variants: HashMap::new(),
            fns: HashMap::new(),
            sigs: HashMap::new(),
            diags: Vec::new(),
            scopes: Vec::new(),
            effs: Vec::new(),
            cur_ret: None,
            quiet: false,
            depth: 0,
            reported_effects: HashSet::new(),
            next_ctx: 1,
        }
    }

    fn diag(&mut self, code: &str, msg: String, span: Span, fix: Option<String>) {
        if self.quiet {
            return;
        }
        let mut d = Diagnostic::new(code, msg, &self.file.clone(), span);
        if let Some(f) = fix {
            d = d.with_fix(f);
        }
        self.diags.push(d);
    }

    // ---- registration ----

    fn register(&mut self, p: &Program) {
        for t in &p.types {
            self.file = if self.prog_file.is_empty() {
                "<program>".to_string()
            } else {
                self.prog_file.clone()
            };
            if self.types.contains_key(&t.name) {
                self.diag(
                    "E_DUP",
                    format!("duplicate type '{}'", t.name),
                    t.span.clone(),
                    Some(format!(
                        "remove or rename the duplicate type '{}'",
                        t.name
                    )),
                );
                continue;
            }
            self.types.insert(t.name.clone(), t.clone());
            if let TypeKind::Variant(vs) = &t.kind {
                for v in vs {
                    if self.user_variants.contains_key(&v.name)
                        || BUILTIN_VARIANT_NAMES.contains(&v.name.as_str())
                    {
                        self.diag(
                            "E_DUP",
                            format!(
                                "duplicate variant '{}' (already defined)",
                                v.name
                            ),
                            v.span.clone(),
                            Some(format!(
                                "rename the variant '{}' or the earlier definition",
                                v.name
                            )),
                        );
                        continue;
                    }
                    self.user_variants
                        .insert(v.name.clone(), (t.name.clone(), v.clone()));
                }
            }
        }
        for f in &p.fns {
            if !f.file.is_empty() {
                self.file = f.file.clone();
            }
            if self.fns.contains_key(&f.name) {
                self.diag(
                    "E_DUP",
                    format!("duplicate function '{}'", f.name),
                    f.span.clone(),
                    Some(format!(
                        "remove or rename the duplicate fn '{}'",
                        f.name
                    )),
                );
                continue;
            }
            self.fns.insert(f.name.clone(), f.clone());
            self.sigs.insert(
                f.name.clone(),
                FnSig {
                    params: f.params.iter().map(|p| p.ty.clone()).collect(),
                    ret: f.ret.clone().unwrap_or(TypeExpr::Unknown),
                    effects: f.effects.clone(),
                },
            );
        }
    }

    fn known_type(&self, name: &str) -> bool {
        BUILTIN_TYPES.contains(&name) || self.types.contains_key(name)
    }

    fn type_candidates(&self) -> BTreeSet<String> {
        let mut s: BTreeSet<String> = BUILTIN_TYPES.iter().map(|x| x.to_string()).collect();
        for k in self.types.keys() {
            s.insert(k.clone());
        }
        s
    }

    fn unknown_type_diag(&mut self, name: &str, span: Span) {
        let sugg = type_alias(name)
            .map(|s| s.to_string())
            .or_else(|| suggest(name, &self.type_candidates()));
        let (msg, fix) = match &sugg {
            Some(s) => (
                format!("unknown type '{}'; did you mean '{}'?", name, s),
                Some(format!("replace '{}' with '{}'", name, s)),
            ),
            None => (
                format!("unknown type '{}'", name),
                Some(format!(
                    "define a type named '{}' or fix the spelling",
                    name
                )),
            ),
        };
        self.diag("E_UNKNOWN_TYPE", msg, span, fix);
    }

    fn check_type_expr(&mut self, t: &TypeExpr, span: Span, depth: usize) {
        if depth > 200 {
            return;
        }
        match t {
            TypeExpr::Unknown => {}
            TypeExpr::Fn(params, ret) => {
                for p in params {
                    self.check_type_expr(p, span.clone(), depth + 1);
                }
                self.check_type_expr(ret, span, depth + 1);
            }
            TypeExpr::Named(name, args) => {
                if !self.known_type(name) {
                    self.unknown_type_diag(name, span.clone());
                } else if !self.types.contains_key(name) {
                    // builtin generic arity
                    let want: Option<usize> = match name.as_str() {
                        "List" | "Option" => Some(1),
                        "Map" | "Result" => Some(2),
                        _ => None,
                    };
                    if let Some(w) = want {
                        if args.len() != w {
                            self.diag(
                                "E_ARITY",
                                format!(
                                    "type '{}' expects {} type argument(s), got {}",
                                    name,
                                    w,
                                    args.len()
                                ),
                                span.clone(),
                                Some(format!(
                                    "write {}<...> with {} type argument(s)",
                                    name, w
                                )),
                            );
                        }
                    }
                }
                for a in args {
                    self.check_type_expr(a, span.clone(), depth + 1);
                }
            }
        }
    }

    fn validate_signatures(&mut self, p: &Program) {
        // type decl field types (first definitions only, deterministic order
        // follows program order via p.types filtered by registration)
        let mut seen_types: HashSet<String> = HashSet::new();
        for t in &p.types {
            if !seen_types.insert(t.name.clone()) {
                continue;
            }
            self.file = if self.prog_file.is_empty() {
                "<program>".to_string()
            } else {
                self.prog_file.clone()
            };
            match &t.kind {
                TypeKind::Record(fields) => {
                    for (_, ty) in fields {
                        self.check_type_expr(ty, t.span.clone(), 0);
                    }
                }
                TypeKind::Variant(vs) => {
                    for v in vs {
                        for f in &v.fields {
                            self.check_type_expr(&f.ty, v.span.clone(), 0);
                        }
                    }
                }
            }
        }
        let mut seen_fns: HashSet<String> = HashSet::new();
        for f in &p.fns {
            if !seen_fns.insert(f.name.clone()) {
                continue;
            }
            if !f.file.is_empty() {
                self.file = f.file.clone();
            }
            let mut seen_params: HashSet<String> = HashSet::new();
            for param in &f.params {
                if !seen_params.insert(param.name.clone()) {
                    self.diag(
                        "E_DUP",
                        format!(
                            "duplicate parameter '{}' in fn '{}'",
                            param.name, f.name
                        ),
                        param.span.clone(),
                        Some(format!(
                            "rename one of the '{}' parameters",
                            param.name
                        )),
                    );
                }
                self.check_type_expr(&param.ty, param.span.clone(), 0);
            }
            if let Some(ret) = &f.ret {
                self.check_type_expr(ret, f.span.clone(), 0);
            }
            let known: BTreeSet<String> =
                KNOWN_EFFECTS.iter().map(|s| s.to_string()).collect();
            for eff in &f.effects {
                if !KNOWN_EFFECTS.contains(&eff.as_str()) {
                    let sugg = suggest(eff, &known);
                    let (msg, fix) = match &sugg {
                        Some(s) => (
                            format!("unknown effect '{}'; did you mean '{}'?", eff, s),
                            Some(format!("replace '{}' with '{}'", eff, s)),
                        ),
                        None => (
                            format!("unknown effect '{}'", eff),
                            Some(format!(
                                "use one of: {}",
                                KNOWN_EFFECTS.join(", ")
                            )),
                        ),
                    };
                    self.diag("E_EFFECT", msg, f.span.clone(), fix);
                }
            }
        }
    }

    // ---- scopes ----

    fn push_scope(&mut self) {
        self.scopes.push(HashMap::new());
    }
    fn pop_scope(&mut self) {
        self.scopes.pop();
    }
    fn bind(&mut self, name: &str, ty: TypeExpr, mutable: bool) {
        if let Some(top) = self.scopes.last_mut() {
            top.insert(name.to_string(), Binding { ty, mutable });
        }
    }
    fn lookup_binding(&self, name: &str) -> Option<Binding> {
        for scope in self.scopes.iter().rev() {
            if let Some(b) = scope.get(name) {
                return Some(b.clone());
            }
        }
        None
    }
    fn lookup(&self, name: &str) -> Option<TypeExpr> {
        self.lookup_binding(name).map(|b| b.ty)
    }

    fn in_scope_names(&self) -> BTreeSet<String> {
        let mut s = BTreeSet::new();
        for scope in &self.scopes {
            for k in scope.keys() {
                s.insert(k.clone());
            }
        }
        s
    }

    fn var_candidates(&self) -> BTreeSet<String> {
        let mut s = self.in_scope_names();
        for k in self.fns.keys() {
            s.insert(k.clone());
        }
        for b in BUILTIN_NAMES.iter() {
            s.insert(b.to_string());
        }
        for k in self.user_variants.keys() {
            s.insert(k.clone());
        }
        for v in BUILTIN_VARIANT_NAMES.iter() {
            s.insert(v.to_string());
        }
        for n in NAMESPACES.iter() {
            s.insert(n.to_string());
        }
        s
    }

    fn variant_lookup(&self, name: &str) -> Option<(String, VariantDecl)> {
        if let Some(v) = self.user_variants.get(name) {
            return Some(v.clone());
        }
        builtin_variant(name)
    }

    fn variant_names(&self) -> BTreeSet<String> {
        let mut s: BTreeSet<String> = self.user_variants.keys().cloned().collect();
        for v in BUILTIN_VARIANT_NAMES.iter() {
            s.insert(v.to_string());
        }
        s
    }

    // ---- effects ----

    fn push_eff(&mut self, fn_name: String, declared: Vec<String>) {
        let id = self.next_ctx;
        self.next_ctx += 1;
        self.effs.push(EffCtx {
            fn_name,
            declared,
            id,
        });
    }
    fn pop_eff(&mut self) {
        self.effs.pop();
    }

    fn require_effects(&mut self, required: &[String], span: Span) {
        if self.quiet || required.is_empty() {
            return;
        }
        let (declared, fname, id) = match self.effs.last() {
            Some(ctx) => (ctx.declared.clone(), ctx.fn_name.clone(), ctx.id),
            None => (Vec::new(), "<anonymous>".to_string(), 0usize),
        };
        for eff in required {
            if !declared.contains(eff)
                && self.reported_effects.insert((id, eff.clone()))
            {
                self.diag(
                    "E_EFFECT",
                    format!(
                        "missing effect '{}': code in fn '{}' performs '{}' but does not declare it",
                        eff, fname, eff
                    ),
                    span.clone(),
                    Some(format!("add !{{{}}} to fn {}", eff, fname)),
                );
            }
        }
    }

    // ---- fn checking ----

    fn check_fn(&mut self, f: &FnDecl) {
        if !f.file.is_empty() {
            self.file = f.file.clone();
        } else if !self.prog_file.is_empty() {
            self.file = self.prog_file.clone();
        }
        self.push_eff(f.name.clone(), f.effects.clone());
        let saved_ret = self.cur_ret.clone();
        self.cur_ret = f.ret.clone();
        self.push_scope();
        for param in &f.params {
            self.bind(&param.name, param.ty.clone(), true);
        }
        let body_ty = self.infer(&f.body, f.ret.clone());
        self.pop_scope();
        self.cur_ret = saved_ret;
        self.pop_eff();
        match &f.ret {
            Some(ann) => {
                if !body_ty.is_unknown() && unify(ann, &body_ty).is_none() {
                    self.diag(
                        "E_TYPE",
                        format!(
                            "fn '{}' declares return type {} but its body returns {}",
                            f.name,
                            ann.display(),
                            body_ty.display()
                        ),
                        f.body.span.clone(),
                        Some(format!(
                            "change the return type of fn {} to {}",
                            f.name,
                            body_ty.display()
                        )),
                    );
                }
            }
            None => {
                if !body_ty.is_unknown() {
                    if let Some(sig) = self.sigs.get_mut(&f.name) {
                        // Only fill for the first definition of this name.
                        let is_first = self
                            .fns
                            .get(&f.name)
                            .map(|d| d.span == f.span)
                            .unwrap_or(false);
                        if is_first {
                            sig.ret = body_ty.clone();
                        }
                    }
                }
            }
        }
    }

    // ---- inference ----

    fn infer(&mut self, e: &Expr, expected: Option<TypeExpr>) -> TypeExpr {
        if self.depth > 400 {
            return unknown();
        }
        self.depth += 1;
        let r = self.infer_inner(e, expected);
        self.depth -= 1;
        r
    }

    fn infer_inner(&mut self, e: &Expr, expected: Option<TypeExpr>) -> TypeExpr {
        match &e.kind {
            ExprKind::Int(_) => named("Int"),
            ExprKind::Float(_) => named("Float"),
            ExprKind::Bool(_) => named("Bool"),
            ExprKind::Text(_) => named("Text"),
            ExprKind::Interpolated(parts) => {
                for part in parts {
                    if let InterpPart::Expr(x) = part {
                        let _ = self.infer(x, None);
                    }
                }
                named("Text")
            }
            ExprKind::List(elems) => {
                if elems.is_empty() {
                    return list_of(unknown());
                }
                let mut acc: Option<TypeExpr> = None;
                for el in elems {
                    let t = self.infer(el, acc.clone());
                    match &acc {
                        None => acc = Some(t),
                        Some(a) => match unify(a, &t) {
                            Some(u) => acc = Some(u),
                            None => {
                                self.diag(
                                    "E_TYPE",
                                    format!(
                                        "list elements have different types: {} and {}",
                                        a.display(),
                                        t.display()
                                    ),
                                    el.span.clone(),
                                    Some(format!(
                                        "make every element type {}",
                                        a.display()
                                    )),
                                );
                            }
                        },
                    }
                }
                list_of(acc.unwrap_or(TypeExpr::Unknown))
            }
            ExprKind::MapLit(entries) => {
                if entries.is_empty() {
                    return named_args("Map", vec![unknown(), unknown()]);
                }
                let mut kacc: Option<TypeExpr> = None;
                let mut vacc: Option<TypeExpr> = None;
                for (k, v) in entries {
                    let kt = self.infer(k, kacc.clone());
                    let vt = self.infer(v, vacc.clone());
                    match &kacc {
                        None => kacc = Some(kt),
                        Some(a) => match unify(a, &kt) {
                            Some(u) => kacc = Some(u),
                            None => self.diag(
                                "E_TYPE",
                                format!(
                                    "map keys have different types: {} and {}",
                                    a.display(),
                                    kt.display()
                                ),
                                k.span.clone(),
                                Some(format!("make every key type {}", a.display())),
                            ),
                        },
                    }
                    match &vacc {
                        None => vacc = Some(vt),
                        Some(a) => match unify(a, &vt) {
                            Some(u) => vacc = Some(u),
                            None => self.diag(
                                "E_TYPE",
                                format!(
                                    "map values have different types: {} and {}",
                                    a.display(),
                                    vt.display()
                                ),
                                v.span.clone(),
                                Some(format!("make every value type {}", a.display())),
                            ),
                        },
                    }
                }
                named_args(
                    "Map",
                    vec![
                        kacc.unwrap_or(TypeExpr::Unknown),
                        vacc.unwrap_or(TypeExpr::Unknown),
                    ],
                )
            }
            ExprKind::Var(name) => self.infer_var(name, e.span.clone()),
            ExprKind::Block(stmts, tail) => self.infer_block(stmts, tail, expected),
            ExprKind::Binary { op, left, right } => {
                self.infer_binary(op, left, right, e.span.clone())
            }
            ExprKind::Unary { op, expr } => {
                let t = self.infer(expr, None);
                match op {
                    UnOp::Neg => {
                        if numeric_ok(&t) {
                            if is_numeric_ty(&t) {
                                t
                            } else {
                                unknown()
                            }
                        } else {
                            self.diag(
                                "E_TYPE",
                                format!("cannot negate {}", t.display()),
                                e.span.clone(),
                                Some(format!(
                                    "apply '-' to a number, got {}",
                                    t.display()
                                )),
                            );
                            unknown()
                        }
                    }
                    UnOp::Not => {
                        if t.is_unknown() || is_bool_ty(&t) {
                            named("Bool")
                        } else {
                            self.diag(
                                "E_TYPE",
                                format!("operator '!' requires Bool, got {}", t.display()),
                                e.span.clone(),
                                Some("use a Bool operand for '!'".to_string()),
                            );
                            named("Bool")
                        }
                    }
                }
            }
            ExprKind::Call {
                func,
                args,
                type_args,
            } => self.infer_call(func, args, type_args, e.span.clone(), expected),
            ExprKind::Pipe { left, right } => {
                let expanded = pipe_to_call((**left).clone(), (**right).clone());
                match expanded.kind {
                    ExprKind::Call {
                        func,
                        args,
                        type_args,
                    } => self.infer_call(&func, &args, &type_args, e.span.clone(), expected),
                    _ => unknown(),
                }
            }
            ExprKind::If { cond, then, else_ } => {
                let ct = self.infer(cond, None);
                if !ct.is_unknown() && !is_bool_ty(&ct) {
                    self.diag(
                        "E_TYPE",
                        format!("if condition must be Bool, got {}", ct.display()),
                        cond.span.clone(),
                        Some("use a comparison or a Bool value as the condition".to_string()),
                    );
                }
                let tt = self.infer(then, expected.clone());
                match else_ {
                    None => tt,
                    Some(el) => {
                        let et = self.infer(el, expected.clone().or(Some(tt.clone())));
                        match unify(&tt, &et) {
                            Some(u) => u,
                            None => {
                                self.diag(
                                    "E_TYPE",
                                    format!(
                                        "if branches have different types: {} and {}",
                                        tt.display(),
                                        et.display()
                                    ),
                                    e.span.clone(),
                                    Some(format!(
                                        "make both branches type {}",
                                        tt.display()
                                    )),
                                );
                                tt
                            }
                        }
                    }
                }
            }
            ExprKind::Match { scrut, arms } => {
                self.infer_match(scrut, arms, e.span.clone(), expected)
            }
            ExprKind::Field { obj, name } => self.infer_field(obj, name, e),
            ExprKind::Index { obj, index } => self.infer_index(obj, index, e.span.clone()),
            ExprKind::RecordLit {
                ty,
                fields,
                spread,
            } => self.infer_record(ty, fields, spread, e.span.clone()),
            ExprKind::Lambda {
                params,
                body,
                effects,
            } => self.infer_lambda(params, body, effects, e.span.clone(), expected),
            ExprKind::Try(inner) => {
                let t = self.infer(inner, None);
                match &t {
                    TypeExpr::Named(n, args) if n == "Result" => {
                        args.first().cloned().unwrap_or(TypeExpr::Unknown)
                    }
                    TypeExpr::Unknown => unknown(),
                    _ => {
                        self.diag(
                            "E_TYPE",
                            format!(
                                "'?' requires a Result value, got {}",
                                t.display()
                            ),
                            e.span.clone(),
                            Some(format!(
                                "match on the {} or handle it with '?' on a Result<_, Error>",
                                t.display()
                            )),
                        );
                        unknown()
                    }
                }
            }
            ExprKind::For { var, iter, body } => {
                let it = self.infer(iter, None);
                let elem = match &it {
                    TypeExpr::Named(n, args) if n == "List" => {
                        args.first().cloned().unwrap_or(TypeExpr::Unknown)
                    }
                    TypeExpr::Named(n, _) if n == "Text" => named("Text"),
                    TypeExpr::Named(n, _) if n == "Bytes" => named("Int"),
                    TypeExpr::Unknown => unknown(),
                    _ => {
                        self.diag(
                            "E_TYPE",
                            format!(
                                "for loop requires a List, range, or Text to iterate, got {}",
                                it.display()
                            ),
                            iter.span.clone(),
                            Some(
                                "iterate over a List<T>, a range like 0..10, or Text"
                                    .to_string(),
                            ),
                        );
                        unknown()
                    }
                };
                self.push_scope();
                self.bind(var, elem, true);
                let _ = self.infer(body, None);
                self.pop_scope();
                unit_ty()
            }
            ExprKind::While { cond, body } => {
                let ct = self.infer(cond, None);
                if !ct.is_unknown() && !is_bool_ty(&ct) {
                    self.diag(
                        "E_TYPE",
                        format!("while condition must be Bool, got {}", ct.display()),
                        cond.span.clone(),
                        Some("use a comparison or a Bool value as the condition".to_string()),
                    );
                }
                let _ = self.infer(body, None);
                unit_ty()
            }
            ExprKind::Return(inner) => {
                let ann = self.cur_ret.clone();
                let t = self.infer(inner, ann.clone());
                match &ann {
                    Some(a) => {
                        if !a.is_unknown()
                            && !t.is_unknown()
                            && unify(a, &t).is_none()
                        {
                            self.diag(
                                "E_TYPE",
                                format!(
                                    "return type mismatch: expected {}, got {}",
                                    a.display(),
                                    t.display()
                                ),
                                inner.span.clone(),
                                Some(format!(
                                    "return a {} value, or change the function return type to {}",
                                    a.display(),
                                    t.display()
                                )),
                            );
                        }
                        a.clone()
                    }
                    None => t,
                }
            }
            ExprKind::Spawn(inner) => {
                let _ = self.infer(inner, None);
                self.require_effects(&["spawn".to_string()], e.span.clone());
                unit_ty()
            }
        }
    }

    fn infer_var(&mut self, name: &str, span: Span) -> TypeExpr {
        if let Some(t) = self.lookup(name) {
            return t;
        }
        if let Some((tyname, decl)) = self.variant_lookup(name) {
            let ret = self.variant_instance_type(name, &tyname, &decl, None);
            if decl.fields.is_empty() {
                // nullary variant used as a value: Idle, None, Unit
                return ret;
            }
            let params: Vec<TypeExpr> = decl.fields.iter().map(|f| f.ty.clone()).collect();
            return TypeExpr::Fn(params, Box::new(ret));
        }
        if let Some(sig) = self.sigs.get(name).cloned() {
            return TypeExpr::Fn(sig.params, Box::new(sig.ret));
        }
        if is_builtin_name(name) {
            return self.builtin_value_type(name);
        }
        if NAMESPACES.contains(&name) {
            return unknown();
        }
        let cands = self.var_candidates();
        let sugg = suggest(name, &cands);
        let (msg, fix) = match &sugg {
            Some(s) => (
                format!("unknown variable '{}'; did you mean '{}'?", name, s),
                Some(format!("replace '{}' with '{}'", name, s)),
            ),
            None => (
                format!("unknown variable '{}'", name),
                Some(format!(
                    "declare '{}' with let, or check the spelling",
                    name
                )),
            ),
        };
        self.diag("E_UNKNOWN_VAR", msg, span, fix);
        unknown()
    }

    fn variant_instance_type(
        &self,
        vname: &str,
        tyname: &str,
        decl: &VariantDecl,
        expected: Option<&TypeExpr>,
    ) -> TypeExpr {
        if let Some(exp) = expected {
            if exp.name() == tyname {
                return exp.clone();
            }
        }
        let f0 = decl
            .fields
            .first()
            .map(|f| f.ty.clone())
            .unwrap_or(TypeExpr::Unknown);
        match tyname {
            "Option" => {
                if vname == "Some" {
                    option_of(f0)
                } else {
                    option_of(unknown())
                }
            }
            "Result" => {
                if vname == "Ok" {
                    result_of(f0, unknown())
                } else {
                    result_of(unknown(), f0)
                }
            }
            "Error" => named("Error"),
            "Unit" => unit_ty(),
            _ => named(tyname),
        }
    }

    fn builtin_value_type(&mut self, name: &str) -> TypeExpr {
        let (mn, mx) = builtin_arity(name);
        // True zero-arg builtins (read_line, time.now) get Fn() -> T;
        // variable-arity ones keep the usual 1-param value type.
        let nparams = if mn == 0 && mx == 0 { 0 } else { mn.max(1) };
        let tys: Vec<TypeExpr> = vec![unknown(); nparams];
        let was_quiet = self.quiet;
        self.quiet = true;
        let ret = builtin_pure_result(name, &tys);
        self.quiet = was_quiet;
        // GUI builtins carry concrete parameter types as values.
        let params = match gui_value_params(name) {
            Some(ps) => ps,
            None => vec![unknown(); nparams],
        };
        TypeExpr::Fn(params, Box::new(ret))
    }

    fn infer_block(
        &mut self,
        stmts: &[Stmt],
        tail: &Option<Box<Expr>>,
        expected: Option<TypeExpr>,
    ) -> TypeExpr {
        self.push_scope();
        for stmt in stmts {
            match &stmt.kind {
                StmtKind::Let {
                    name,
                    mutable,
                    ty,
                    value,
                } => {
                    if let Some(a) = ty {
                        self.check_type_expr(a, stmt.span.clone(), 0);
                    }
                    let vt = self.infer(value, ty.clone());
                    let bty = match ty {
                        Some(a) => {
                            if !a.is_unknown()
                                && !vt.is_unknown()
                                && unify(a, &vt).is_none()
                            {
                                self.diag(
                                    "E_TYPE",
                                    format!(
                                        "let '{}' is annotated {} but the value is {}",
                                        name,
                                        a.display(),
                                        vt.display()
                                    ),
                                    stmt.span.clone(),
                                    Some(format!(
                                        "change the type of '{}' to {} or remove the annotation",
                                        name,
                                        vt.display()
                                    )),
                                );
                            }
                            a.clone()
                        }
                        None => vt,
                    };
                    self.bind(name, bty, *mutable);
                }
                StmtKind::Assign { name, value } => {
                    let bound = self.lookup_binding(name);
                    let exp = bound.as_ref().map(|b| b.ty.clone());
                    let vt = self.infer(value, exp.clone());
                    match bound {
                        None => {
                            let cands = self.var_candidates();
                            let sugg = suggest(name, &cands);
                            let (msg, fix) = match &sugg {
                                Some(s) => (
                                    format!(
                                        "cannot assign to unknown variable '{}'; did you mean '{}'?",
                                        name, s
                                    ),
                                    Some(format!(
                                        "declare it with var: var {} = ... (or replace with '{}')",
                                        name, s
                                    )),
                                ),
                                None => (
                                    format!("cannot assign to unknown variable '{}'", name),
                                    Some(format!(
                                        "declare it with var: var {} = ...",
                                        name
                                    )),
                                ),
                            };
                            self.diag("E_ASSIGN", msg, stmt.span.clone(), fix);
                        }
                        Some(b) if !b.mutable => {
                            self.diag(
                                "E_ASSIGN",
                                format!(
                                    "cannot assign to '{}': it was declared with let (immutable)",
                                    name
                                ),
                                stmt.span.clone(),
                                Some(format!(
                                    "declare it with var: var {} = ...",
                                    name
                                )),
                            );
                        }
                        Some(b) => {
                            if !b.ty.is_unknown()
                                && !vt.is_unknown()
                                && unify(&b.ty, &vt).is_none()
                            {
                                self.diag(
                                    "E_TYPE",
                                    format!(
                                        "cannot assign {} to '{}' of type {}",
                                        vt.display(),
                                        name,
                                        b.ty.display()
                                    ),
                                    stmt.span.clone(),
                                    Some(format!(
                                        "assign a {} value to '{}'",
                                        b.ty.display(),
                                        name
                                    )),
                                );
                            }
                        }
                    }
                }
                StmtKind::Expr(e) => {
                    let _ = self.infer(e, None);
                }
            }
        }
        let result = match tail {
            Some(t) => self.infer(t, expected),
            None => unit_ty(),
        };
        self.pop_scope();
        result
    }

    fn infer_binary(
        &mut self,
        op: &BinOp,
        left: &Expr,
        right: &Expr,
        span: Span,
    ) -> TypeExpr {
        let lt = self.infer(left, None);
        let rt = self.infer(right, None);
        match op {
            BinOp::Add => {
                if is_text_ty(&lt) && is_text_ty(&rt) {
                    return named("Text");
                }
                if let (Some(le), Some(re)) = (list_elem(&lt), list_elem(&rt)) {
                    if lt.name() == "List" && rt.name() == "List" {
                        return match unify(&le, &re) {
                            Some(u) => list_of(u),
                            None => {
                                self.diag(
                                    "E_TYPE",
                                    format!(
                                        "operator '+' cannot combine {} and {}",
                                        lt.display(),
                                        rt.display()
                                    ),
                                    span,
                                    Some(format!(
                                        "make the list elements the same type ({} vs {})",
                                        le.display(),
                                        re.display()
                                    )),
                                );
                                lt
                            }
                        };
                    }
                }
                if numeric_ok(&lt) && numeric_ok(&rt) {
                    numeric_result(&lt, &rt)
                } else {
                    self.diag(
                        "E_TYPE",
                        format!(
                            "operator '+' cannot be applied to {} and {}",
                            lt.display(),
                            rt.display()
                        ),
                        span,
                        Some(
                            "use numbers for '+', or Text + Text to concatenate"
                                .to_string(),
                        ),
                    );
                    unknown()
                }
            }
            BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Mod => {
                let sym = match op {
                    BinOp::Sub => "-",
                    BinOp::Mul => "*",
                    BinOp::Div => "/",
                    _ => "%",
                };
                if numeric_ok(&lt) && numeric_ok(&rt) {
                    numeric_result(&lt, &rt)
                } else {
                    self.diag(
                        "E_TYPE",
                        format!(
                            "operator '{}' requires numbers, got {} and {}",
                            sym,
                            lt.display(),
                            rt.display()
                        ),
                        span,
                        Some(format!(
                            "use numbers with '{}'",
                            sym
                        )),
                    );
                    unknown()
                }
            }
            BinOp::Eq | BinOp::Ne => named("Bool"),
            BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                if comparable_pair(&lt, &rt) {
                    named("Bool")
                } else {
                    self.diag(
                        "E_TYPE",
                        format!(
                            "cannot compare {} and {}",
                            lt.display(),
                            rt.display()
                        ),
                        span,
                        Some(format!(
                            "compare values of the same type ({} vs {})",
                            lt.display(),
                            rt.display()
                        )),
                    );
                    named("Bool")
                }
            }
            BinOp::And | BinOp::Or => {
                let sym = if matches!(op, BinOp::And) { "&&" } else { "||" };
                let bad = |t: &TypeExpr| !t.is_unknown() && !is_bool_ty(t);
                if bad(&lt) || bad(&rt) {
                    self.diag(
                        "E_TYPE",
                        format!(
                            "operator '{}' requires Bool operands, got {} and {}",
                            sym,
                            lt.display(),
                            rt.display()
                        ),
                        span,
                        Some(format!("use Bool operands with '{}'", sym)),
                    );
                }
                named("Bool")
            }
            BinOp::Range => {
                if (lt.is_unknown() || is_int_ty(&lt)) && (rt.is_unknown() || is_int_ty(&rt)) {
                    list_of(named("Int"))
                } else {
                    self.diag(
                        "E_TYPE",
                        format!(
                            "range bounds must be Int, got {} and {}",
                            lt.display(),
                            rt.display()
                        ),
                        span,
                        Some("use Int bounds, e.g. 0..10".to_string()),
                    );
                    list_of(named("Int"))
                }
            }
        }
    }

    fn infer_field(&mut self, obj: &Expr, name: &str, whole: &Expr) -> TypeExpr {
        // Dotted builtin fast path (fs.read_text, json.decode, ...), unless
        // the root is a local variable shadowing the namespace.
        if let Some(dotted) = collect_dotted(whole) {
            let root = dotted_root(whole).unwrap_or_default();
            if self.lookup(&root).is_none() {
                if is_builtin_name(&dotted) {
                    return self.builtin_value_type(&dotted);
                }
                if NAMESPACES.contains(&root.as_str()) {
                    let mut cands = BTreeSet::new();
                    for b in BUILTIN_NAMES.iter() {
                        cands.insert(b.to_string());
                    }
                    let sugg = suggest(&dotted, &cands);
                    let (msg, fix) = match sugg {
                        Some(s) => (
                            format!("unknown builtin '{}'; did you mean '{}'?", dotted, s),
                            Some(format!("replace '{}' with '{}'", dotted, s)),
                        ),
                        None => (
                            format!("unknown builtin '{}'", dotted),
                            Some("check the builtin name".to_string()),
                        ),
                    };
                    self.diag("E_UNKNOWN_VAR", msg, whole.span.clone(), fix);
                    return unknown();
                }
            }
        }
        let ot = self.infer(obj, None);
        match &ot {
            TypeExpr::Unknown => unknown(),
            TypeExpr::Named(base, _) => {
                match self.types.get(base).map(|d| (base.clone(), d.kind.clone())) {
                    Some((_, TypeKind::Record(fields))) => {
                        for (fname, fty) in &fields {
                            if fname == name {
                                return fty.clone();
                            }
                        }
                        let cands: BTreeSet<String> =
                            fields.iter().map(|(n, _)| n.clone()).collect();
                        let sugg = suggest(name, &cands);
                        let (msg, fix) = match sugg {
                            Some(s) => (
                                format!(
                                    "type {} has no field '{}'; did you mean '{}'?",
                                    base, name, s
                                ),
                                Some(format!("replace '{}' with '{}'", name, s)),
                            ),
                            None => (
                                format!("type {} has no field '{}'", base, name),
                                Some(format!(
                                    "use one of the fields of {}: {}",
                                    base,
                                    fields
                                        .iter()
                                        .map(|(n, _)| n.as_str())
                                        .collect::<Vec<_>>()
                                        .join(", ")
                                )),
                            ),
                        };
                        self.diag("E_FIELD", msg, whole.span.clone(), fix);
                        unknown()
                    }
                    Some((_, TypeKind::Variant(vs))) => {
                        let mut all_fields: Vec<(String, TypeExpr)> = Vec::new();
                        for v in &vs {
                            for f in &v.fields {
                                if let Some(fn_) = &f.name {
                                    if !all_fields.iter().any(|(n, _)| n == fn_) {
                                        all_fields.push((fn_.clone(), f.ty.clone()));
                                    }
                                }
                            }
                        }
                        for (fname, fty) in &all_fields {
                            if fname == name {
                                return fty.clone();
                            }
                        }
                        let cands: BTreeSet<String> =
                            all_fields.iter().map(|(n, _)| n.clone()).collect();
                        let sugg = suggest(name, &cands);
                        let msg = match &sugg {
                            Some(s) => format!(
                                "type {} has no field '{}'; did you mean '{}'?",
                                base, name, s
                            ),
                            None => format!("type {} has no field '{}'", base, name),
                        };
                        let fix = sugg.map(|s| format!("replace '{}' with '{}'", name, &s));
                        self.diag("E_FIELD", msg, whole.span.clone(), fix);
                        unknown()
                    }
                    None => {
                        self.diag(
                            "E_FIELD",
                            format!("type {} has no field '{}'", ot.display(), name),
                            whole.span.clone(),
                            Some(format!(
                                "remove '.{}' or check the fields of {}",
                                name,
                                ot.display()
                            )),
                        );
                        unknown()
                    }
                }
            }
            TypeExpr::Fn(_, _) => {
                self.diag(
                    "E_FIELD",
                    format!("function values have no field '{}'", name),
                    whole.span.clone(),
                    Some(format!("call the function instead of using '.{}'", name)),
                );
                unknown()
            }
        }
    }

    fn infer_index(&mut self, obj: &Expr, index: &Expr, span: Span) -> TypeExpr {
        let ot = self.infer(obj, None);
        let it = self.infer(index, None);
        match &ot {
            TypeExpr::Unknown => unknown(),
            TypeExpr::Named(n, args) if n == "List" => {
                if !it.is_unknown() && !is_int_ty(&it) {
                    self.diag(
                        "E_TYPE",
                        format!("list index must be Int, got {}", it.display()),
                        index.span.clone(),
                        Some("index a List with an Int".to_string()),
                    );
                }
                args.first().cloned().unwrap_or(TypeExpr::Unknown)
            }
            TypeExpr::Named(n, _) if n == "Map" => {
                if let Some((kt, vt)) = map_kv(&ot) {
                    if !kt.is_unknown()
                        && !it.is_unknown()
                        && unify(&kt, &it).is_none()
                    {
                        self.diag(
                            "E_TYPE",
                            format!(
                                "map index must be {}, got {}",
                                kt.display(),
                                it.display()
                            ),
                            index.span.clone(),
                            Some(format!(
                                "use a {} key to index this Map",
                                kt.display()
                            )),
                        );
                    }
                    vt
                } else {
                    unknown()
                }
            }
            TypeExpr::Named(n, _) if n == "Text" => {
                if !it.is_unknown() && !is_int_ty(&it) {
                    self.diag(
                        "E_TYPE",
                        format!("Text index must be Int, got {}", it.display()),
                        index.span.clone(),
                        Some("index Text with an Int".to_string()),
                    );
                }
                named("Text")
            }
            TypeExpr::Named(n, _) if n == "Bytes" => named("Int"),
            _ => {
                self.diag(
                    "E_TYPE",
                    format!("cannot index a value of type {}", ot.display()),
                    span,
                    Some(format!(
                        "index a List, Map, or Text, not {}",
                        ot.display()
                    )),
                );
                unknown()
            }
        }
    }

    fn infer_record(
        &mut self,
        ty: &Option<String>,
        fields: &[(String, Expr)],
        spread: &Option<Box<Expr>>,
        span: Span,
    ) -> TypeExpr {
        let spread_ty = match spread {
            Some(s) => Some(self.infer(s, None)),
            None => None,
        };
        match ty {
            None => {
                for (_, v) in fields {
                    let _ = self.infer(v, None);
                }
                spread_ty.unwrap_or(TypeExpr::Unknown)
            }
            Some(tname) => {
                let decl = self.types.get(tname).cloned();
                match decl {
                    Some(d) => match &d.kind {
                        TypeKind::Record(decl_fields) => {
                            let mut provided: HashSet<String> = HashSet::new();
                            for (fname, vexpr) in fields {
                                provided.insert(fname.clone());
                                let fty = decl_fields
                                    .iter()
                                    .find(|(n, _)| n == fname)
                                    .map(|(_, t)| t.clone());
                                let vt = self.infer(vexpr, fty.clone());
                                match fty {
                                    Some(ft) => {
                                        if !ft.is_unknown()
                                            && !vt.is_unknown()
                                            && unify(&ft, &vt).is_none()
                                        {
                                            self.diag(
                                                "E_TYPE",
                                                format!(
                                                    "field '{}' of {} expects {}, got {}",
                                                    fname,
                                                    tname,
                                                    ft.display(),
                                                    vt.display()
                                                ),
                                                vexpr.span.clone(),
                                                Some(format!(
                                                    "give field '{}' a {} value",
                                                    fname,
                                                    ft.display()
                                                )),
                                            );
                                        }
                                    }
                                    None => {
                                        let cands: BTreeSet<String> = decl_fields
                                            .iter()
                                            .map(|(n, _)| n.clone())
                                            .collect();
                                        let sugg = suggest(fname, &cands);
                                        let (msg, fix) = match sugg {
                                            Some(s) => (
                                                format!(
                                                    "record {} has no field '{}'; did you mean '{}'?",
                                                    tname, fname, s
                                                ),
                                                Some(format!(
                                                    "replace '{}' with '{}'",
                                                    fname, s
                                                )),
                                            ),
                                            None => (
                                                format!(
                                                    "record {} has no field '{}'",
                                                    tname, fname
                                                ),
                                                Some(format!(
                                                    "use a field of {}: {}",
                                                    tname,
                                                    decl_fields
                                                        .iter()
                                                        .map(|(n, _)| n.as_str())
                                                        .collect::<Vec<_>>()
                                                        .join(", ")
                                                )),
                                            ),
                                        };
                                        self.diag(
                                            "E_FIELD",
                                            msg,
                                            vexpr.span.clone(),
                                            fix,
                                        );
                                    }
                                }
                            }
                            if spread.is_none() {
                                let missing: Vec<String> = decl_fields
                                    .iter()
                                    .map(|(n, _)| n.clone())
                                    .filter(|n| !provided.contains(n))
                                    .collect();
                                if !missing.is_empty() {
                                    self.diag(
                                        "E_FIELD",
                                        format!(
                                            "record {} literal is missing field(s): {}",
                                            tname,
                                            missing.join(", ")
                                        ),
                                        span.clone(),
                                        Some(format!(
                                            "add field(s) {} to the {} literal",
                                            missing
                                                .iter()
                                                .map(|m| format!("{}: ...", m))
                                                .collect::<Vec<_>>()
                                                .join(", "),
                                            tname
                                        )),
                                    );
                                }
                            }
                            if let Some(st) = &spread_ty {
                                if !st.is_unknown() && st.name() != tname.as_str() {
                                    self.diag(
                                        "E_TYPE",
                                        format!(
                                            "spread value has type {} but record is {}",
                                            st.display(),
                                            tname
                                        ),
                                        span.clone(),
                                        Some(format!(
                                            "spread a {} value into the {} literal",
                                            tname, tname
                                        )),
                                    );
                                }
                            }
                            named(tname)
                        }
                        TypeKind::Variant(_) => {
                            for (_, v) in fields {
                                let _ = self.infer(v, None);
                            }
                            self.diag(
                                "E_TYPE",
                                format!(
                                    "'{}' is a variant type, not a record type",
                                    tname
                                ),
                                span.clone(),
                                Some(format!(
                                    "construct it with a variant constructor, e.g. VariantName(...)"
                                )),
                            );
                            named(tname)
                        }
                    },
                    None => {
                        for (_, v) in fields {
                            let _ = self.infer(v, None);
                        }
                        if BUILTIN_TYPES.contains(&tname.as_str()) {
                            self.diag(
                                "E_TYPE",
                                format!("'{}' is not a record type", tname),
                                span.clone(),
                                Some(format!(
                                    "use a record type you define with 'type Name = {{ ... }}'"
                                )),
                            );
                        } else {
                            self.unknown_type_diag(tname, span.clone());
                        }
                        unknown()
                    }
                }
            }
        }
    }

    fn infer_lambda(
        &mut self,
        params: &[Param],
        body: &Expr,
        effects: &[String],
        span: Span,
        expected: Option<TypeExpr>,
    ) -> TypeExpr {
        let known: BTreeSet<String> = KNOWN_EFFECTS.iter().map(|s| s.to_string()).collect();
        for eff in effects {
            if !KNOWN_EFFECTS.contains(&eff.as_str()) {
                let sugg = suggest(eff, &known);
                let (msg, fix) = match sugg {
                    Some(s) => (
                        format!("unknown effect '{}'; did you mean '{}'?", eff, s),
                        Some(format!("replace '{}' with '{}'", eff, s)),
                    ),
                    None => (
                        format!("unknown effect '{}'", eff),
                        Some(format!("use one of: {}", KNOWN_EFFECTS.join(", "))),
                    ),
                };
                self.diag("E_EFFECT", msg, span.clone(), fix);
            }
        }
        let exp_fn = match &expected {
            Some(TypeExpr::Fn(ps, r)) => Some((ps.clone(), (**r).clone())),
            _ => None,
        };
        let enclosing_fn = self
            .effs
            .last()
            .map(|c| c.fn_name.clone())
            .unwrap_or_else(|| "<anonymous>".to_string());
        self.push_eff(enclosing_fn, effects.to_vec());
        let saved_ret = self.cur_ret.clone();
        self.cur_ret = exp_fn.as_ref().map(|(_, r)| r.clone());
        self.push_scope();
        let mut ptys: Vec<TypeExpr> = Vec::new();
        let mut seen: HashSet<String> = HashSet::new();
        for (i, param) in params.iter().enumerate() {
            if !seen.insert(param.name.clone()) {
                self.diag(
                    "E_DUP",
                    format!("duplicate lambda parameter '{}'", param.name),
                    param.span.clone(),
                    Some(format!("rename one of the '{}' parameters", param.name)),
                );
            }
            let ty = if !param.ty.is_unknown() {
                self.check_type_expr(&param.ty, param.span.clone(), 0);
                param.ty.clone()
            } else if let Some((ps, _)) = &exp_fn {
                ps.get(i).cloned().unwrap_or(TypeExpr::Unknown)
            } else {
                TypeExpr::Unknown
            };
            ptys.push(ty.clone());
            self.bind(&param.name, ty, true);
        }
        let body_expected = exp_fn.as_ref().map(|(_, r)| r.clone());
        let body_ty = self.infer(body, body_expected);
        self.pop_scope();
        self.cur_ret = saved_ret;
        self.pop_eff();
        TypeExpr::Fn(ptys, Box::new(body_ty))
    }

    // ---- match ----

    fn variant_type_names(&self, ty: &TypeExpr) -> Option<Vec<String>> {
        let name = ty.name();
        match name {
            "Option" => return Some(vec!["Some".into(), "None".into()]),
            "Result" => return Some(vec!["Ok".into(), "Err".into()]),
            "Error" => return Some(vec!["Error".into()]),
            "Unit" => return Some(vec!["Unit".into()]),
            _ => {}
        }
        match self.types.get(name) {
            Some(d) => match &d.kind {
                TypeKind::Variant(vs) => {
                    Some(vs.iter().map(|v| v.name.clone()).collect())
                }
                TypeKind::Record(_) => None,
            },
            None => None,
        }
    }

    fn check_literal_pat(
        &mut self,
        pat_ty: &TypeExpr,
        scrut_ty: &TypeExpr,
        span: Span,
        what: &str,
    ) {
        if scrut_ty.is_unknown() || pat_ty.is_unknown() {
            return;
        }
        if unify(pat_ty, scrut_ty).is_none() {
            self.diag(
                "E_PATTERN",
                format!(
                    "pattern {} has type {} but scrutinee has type {}",
                    what,
                    pat_ty.display(),
                    scrut_ty.display()
                ),
                span,
                Some(format!(
                    "match {} values here, or use a wildcard '_' arm",
                    scrut_ty.display()
                )),
            );
        }
    }

    fn bind_pattern(&mut self, pat: &Pattern, ty: &TypeExpr, span: Span) -> Cover {
        match pat {
            Pattern::Wildcard => Cover::Wildcard,
            Pattern::Var(name) => {
                self.bind(name, ty.clone(), false);
                Cover::Wildcard
            }
            Pattern::Int(i) => {
                self.check_literal_pat(&named("Int"), ty, span, &i.to_string());
                Cover::Other
            }
            Pattern::Float(f) => {
                self.check_literal_pat(&named("Float"), ty, span, &f.to_string());
                Cover::Other
            }
            Pattern::Bool(b) => {
                self.check_literal_pat(&named("Bool"), ty, span, &b.to_string());
                Cover::BoolLit(*b)
            }
            Pattern::Text(s) => {
                self.check_literal_pat(
                    &named("Text"),
                    ty,
                    span,
                    &format!("\"{}\"", s),
                );
                Cover::Other
            }
            Pattern::List(pats) => {
                let elem = match list_elem(ty) {
                    Some(e) => e,
                    None => {
                        if !ty.is_unknown() {
                            self.diag(
                                "E_PATTERN",
                                format!(
                                    "list pattern cannot match a value of type {}",
                                    ty.display()
                                ),
                                span.clone(),
                                Some(format!(
                                    "use a List pattern only on List values, not {}",
                                    ty.display()
                                )),
                            );
                        }
                        unknown()
                    }
                };
                for p in pats {
                    let _ = self.bind_pattern(p, &elem, span.clone());
                }
                Cover::Other
            }
            Pattern::Variant { name, args } => {
                match self.variant_lookup(name) {
                    None => {
                        let cands = self.variant_names();
                        let sugg = suggest(name, &cands);
                        let (msg, fix) = match sugg {
                            Some(s) => (
                                format!(
                                    "unknown variant '{}'; did you mean '{}'?",
                                    name, s
                                ),
                                Some(format!("replace '{}' with '{}'", name, s)),
                            ),
                            None => (
                                format!("unknown variant '{}'", name),
                                Some(format!(
                                    "use a variant of {}",
                                    if ty.is_unknown() {
                                        "the matched type".to_string()
                                    } else {
                                        ty.display()
                                    }
                                )),
                            ),
                        };
                        self.diag("E_PATTERN", msg, span.clone(), fix);
                        for a in args {
                            let _ = self.bind_pattern(a, &unknown(), span.clone());
                        }
                        Cover::Other
                    }
                    Some((owner, decl)) => {
                        if !ty.is_unknown() && ty.name() != owner.as_str() {
                            self.diag(
                                "E_PATTERN",
                                format!(
                                    "variant '{}' belongs to {} but scrutinee has type {}",
                                    name,
                                    owner,
                                    ty.display()
                                ),
                                span.clone(),
                                Some(format!(
                                    "match on a {} value here, or use its variants ({})",
                                    owner,
                                    self.variant_type_names(ty)
                                        .map(|v| v.join(", "))
                                        .unwrap_or_default()
                                )),
                            );
                        }
                        if args.len() != decl.fields.len() {
                            self.diag(
                                "E_ARITY",
                                format!(
                                    "variant '{}' expects {} pattern argument(s), got {}",
                                    name,
                                    decl.fields.len(),
                                    args.len()
                                ),
                                span.clone(),
                                Some(format!(
                                    "write {}({}) with {} argument(s)",
                                    name,
                                    decl.fields
                                        .iter()
                                        .map(|f| match &f.name {
                                            Some(n) => n.clone(),
                                            None => "_".to_string(),
                                        })
                                        .collect::<Vec<_>>()
                                        .join(", "),
                                    decl.fields.len()
                                )),
                            );
                        }
                        for (i, a) in args.iter().enumerate() {
                            let fty = decl
                                .fields
                                .get(i)
                                .map(|f| f.ty.clone())
                                .unwrap_or(TypeExpr::Unknown);
                            let _ = self.bind_pattern(a, &fty, span.clone());
                        }
                        if ty.is_unknown() || ty.name() == owner.as_str() {
                            Cover::Variant(name.clone())
                        } else {
                            Cover::Other
                        }
                    }
                }
            }
        }
    }

    fn infer_match(
        &mut self,
        scrut: &Expr,
        arms: &[MatchArm],
        span: Span,
        expected: Option<TypeExpr>,
    ) -> TypeExpr {
        let st = self.infer(scrut, None);
        let mut acc: Option<TypeExpr> = None;
        let mut covers: Vec<Cover> = Vec::new();
        for arm in arms {
            self.push_scope();
            let exp = expected.clone().or_else(|| acc.clone());
            let cover = self.bind_pattern(&arm.pattern, &st, arm.span.clone());
            covers.push(cover);
            let bt = self.infer(&arm.body, exp);
            self.pop_scope();
            match &acc {
                None => acc = Some(bt),
                Some(a) => match unify(a, &bt) {
                    Some(u) => acc = Some(u),
                    None => {
                        self.diag(
                            "E_TYPE",
                            format!(
                                "match arms have different types: {} and {}",
                                a.display(),
                                bt.display()
                            ),
                            arm.span.clone(),
                            Some(format!(
                                "make every arm return {}",
                                a.display()
                            )),
                        );
                    }
                },
            }
        }
        // Exhaustiveness
        let has_wildcard = covers.iter().any(|c| matches!(c, Cover::Wildcard));
        if !has_wildcard && !st.is_unknown() {
            if is_bool_ty(&st) {
                let mut has_true = false;
                let mut has_false = false;
                for c in &covers {
                    match c {
                        Cover::BoolLit(true) => has_true = true,
                        Cover::BoolLit(false) => has_false = true,
                        _ => {}
                    }
                }
                let mut missing: Vec<String> = Vec::new();
                if !has_true {
                    missing.push("true".to_string());
                }
                if !has_false {
                    missing.push("false".to_string());
                }
                if !missing.is_empty() {
                    self.diag(
                        "E_MATCH",
                        format!(
                            "match on Bool is not exhaustive; missing: {}",
                            missing.join(", ")
                        ),
                        span.clone(),
                        Some(format!(
                            "add arm(s) for {} or a wildcard '_' arm",
                            missing.join(", ")
                        )),
                    );
                }
            } else if let Some(vnames) = self.variant_type_names(&st) {
                let covered: HashSet<String> = covers
                    .iter()
                    .filter_map(|c| match c {
                        Cover::Variant(n) => Some(n.clone()),
                        _ => None,
                    })
                    .collect();
                let missing: Vec<String> = vnames
                    .into_iter()
                    .filter(|n| !covered.contains(n))
                    .collect();
                if !missing.is_empty() {
                    self.diag(
                        "E_MATCH",
                        format!(
                            "match on {} is not exhaustive; missing variant(s): {}",
                            st.display(),
                            missing.join(", ")
                        ),
                        span.clone(),
                        Some(format!(
                            "add arm(s) for {} or a wildcard '_' arm",
                            missing.join(", ")
                        )),
                    );
                }
            }
        }
        acc.unwrap_or(TypeExpr::Unknown)
    }

    // ---- calls ----

    fn classify_callee(&mut self, func: &Expr) -> CalleeKind {
        match &func.kind {
            ExprKind::Var(name) => {
                if let Some(t) = self.lookup(name) {
                    return CalleeKind::FnType(t);
                }
                if self.variant_lookup(name).is_some() {
                    return CalleeKind::VariantCtor(name.clone());
                }
                if self.sigs.contains_key(name) {
                    return CalleeKind::UserFn(name.clone());
                }
                if is_builtin_name(name) {
                    return CalleeKind::Builtin(name.clone());
                }
                let _ = self.infer(func, None); // emits unknown-variable diag
                CalleeKind::Unknown
            }
            ExprKind::Field { .. } => {
                if let Some(dotted) = collect_dotted(func) {
                    let root = dotted_root(func).unwrap_or_default();
                    if self.lookup(&root).is_none() {
                        if is_builtin_name(&dotted) {
                            return CalleeKind::Builtin(dotted);
                        }
                        if NAMESPACES.contains(&root.as_str()) {
                            let mut cands: BTreeSet<String> = BUILTIN_NAMES
                                .iter()
                                .map(|s| s.to_string())
                                .collect();
                            cands.insert("json.encode".to_string());
                            let sugg = suggest(&dotted, &cands);
                            let (msg, fix) = match sugg {
                                Some(s) => (
                                    format!(
                                        "unknown builtin '{}'; did you mean '{}'?",
                                        dotted, s
                                    ),
                                    Some(format!("replace '{}' with '{}'", dotted, s)),
                                ),
                                None => (
                                    format!("unknown builtin '{}'", dotted),
                                    Some("check the builtin name".to_string()),
                                ),
                            };
                            self.diag("E_UNKNOWN_VAR", msg, func.span.clone(), fix);
                            return CalleeKind::Unknown;
                        }
                    }
                }
                CalleeKind::FnType(self.infer(func, None))
            }
            _ => CalleeKind::FnType(self.infer(func, None)),
        }
    }

    fn arg_type_mismatch(
        &mut self,
        what: String,
        expected: &TypeExpr,
        actual: &TypeExpr,
        span: Span,
    ) {
        if !expected.is_unknown()
            && !actual.is_unknown()
            && unify(expected, actual).is_none()
        {
            self.diag(
                "E_TYPE",
                format!(
                    "{} expects {}, got {}",
                    what,
                    expected.display(),
                    actual.display()
                ),
                span,
                Some(format!(
                    "pass a {} value here",
                    expected.display()
                )),
            );
        }
    }

    fn infer_call(
        &mut self,
        func: &Expr,
        args: &[CallArg],
        type_args: &[TypeExpr],
        span: Span,
        expected: Option<TypeExpr>,
    ) -> TypeExpr {
        for ta in type_args {
            self.check_type_expr(ta, span.clone(), 0);
        }
        let kind = self.classify_callee(func);
        match kind {
            CalleeKind::UserFn(name) => {
                let sig = self.sigs.get(&name).cloned().unwrap_or_default();
                self.require_effects(&sig.effects, span.clone());
                self.call_user_fn(&name, &sig, args, span)
            }
            CalleeKind::Builtin(name) => {
                let effs: Vec<String> =
                    builtin_effects(&name).iter().map(|s| s.to_string()).collect();
                self.require_effects(&effs, span.clone());
                self.call_builtin(&name, args, type_args, span, expected)
            }
            CalleeKind::VariantCtor(name) => {
                self.call_variant(&name, args, span, expected)
            }
            CalleeKind::FnType(ft) => {
                // infer args first (plain), then check against Fn type
                let tys: Vec<TypeExpr> = args
                    .iter()
                    .map(|a| self.infer(&a.value, None))
                    .collect();
                match ft {
                    TypeExpr::Fn(params, ret) => {
                        if args.len() != params.len() {
                            self.diag(
                                "E_ARITY",
                                format!(
                                    "function value expects {} argument(s), got {}",
                                    params.len(),
                                    args.len()
                                ),
                                span.clone(),
                                Some(format!(
                                    "pass {} argument(s)",
                                    params.len()
                                )),
                            );
                        }
                        for (i, a) in args.iter().enumerate() {
                            if let Some(pt) = params.get(i) {
                                self.arg_type_mismatch(
                                    format!("argument {}", i + 1),
                                    pt,
                                    &tys[i],
                                    a.value.span.clone(),
                                );
                            }
                        }
                        (*ret).clone()
                    }
                    TypeExpr::Unknown => unknown(),
                    other => {
                        self.diag(
                            "E_CALL",
                            format!(
                                "cannot call a value of type {}",
                                other.display()
                            ),
                            span.clone(),
                            Some(format!(
                                "call a function value instead of a {}",
                                other.display()
                            )),
                        );
                        unknown()
                    }
                }
            }
            CalleeKind::Unknown => {
                for a in args {
                    let _ = self.infer(&a.value, None);
                }
                unknown()
            }
        }
    }

    fn call_user_fn(
        &mut self,
        name: &str,
        sig: &FnSig,
        args: &[CallArg],
        span: Span,
    ) -> TypeExpr {
        let param_names: Vec<String> = self
            .fns
            .get(name)
            .map(|d| d.params.iter().map(|p| p.name.clone()).collect())
            .unwrap_or_default();
        let has_named = args.iter().any(|a| a.name.is_some());
        let mut mapping: Vec<Option<usize>> = vec![None; args.len()];
        if !has_named {
            if args.len() != sig.params.len() {
                self.diag(
                    "E_ARITY",
                    format!(
                        "fn '{}' expects {} argument(s), got {}",
                        name,
                        sig.params.len(),
                        args.len()
                    ),
                    span.clone(),
                    Some(format!(
                        "pass {} argument(s) to fn '{}'",
                        sig.params.len(),
                        name
                    )),
                );
            }
            for i in 0..args.len() {
                if i < sig.params.len() {
                    mapping[i] = Some(i);
                }
            }
        } else {
            let mut used = vec![false; sig.params.len()];
            let mut next_pos = 0usize;
            for (i, a) in args.iter().enumerate() {
                if let Some(an) = &a.name {
                    match param_names.iter().position(|pn| pn == an) {
                        Some(pi) => {
                            if used[pi] {
                                self.diag(
                                    "E_ARITY",
                                    format!(
                                        "argument '{}' was passed twice to fn '{}'",
                                        an, name
                                    ),
                                    a.value.span.clone(),
                                    Some(format!(
                                        "pass '{}' only once",
                                        an
                                    )),
                                );
                            } else {
                                used[pi] = true;
                                mapping[i] = Some(pi);
                            }
                        }
                        None => {
                            let cands: BTreeSet<String> =
                                param_names.iter().cloned().collect();
                            let sugg = suggest(an, &cands);
                            let (msg, fix) = match sugg {
                                Some(s) => (
                                    format!(
                                        "fn '{}' has no parameter '{}'; did you mean '{}'?",
                                        name, an, s
                                    ),
                                    Some(format!("replace '{}' with '{}'", an, s)),
                                ),
                                None => (
                                    format!("fn '{}' has no parameter '{}'", name, an),
                                    Some(format!(
                                        "use one of the parameters of fn '{}': {}",
                                        name,
                                        param_names.join(", ")
                                    )),
                                ),
                            };
                            self.diag("E_ARITY", msg, a.value.span.clone(), fix);
                        }
                    }
                } else {
                    while next_pos < sig.params.len() && used[next_pos] {
                        next_pos += 1;
                    }
                    if next_pos < sig.params.len() {
                        mapping[i] = Some(next_pos);
                        used[next_pos] = true;
                        next_pos += 1;
                    } else {
                        self.diag(
                            "E_ARITY",
                            format!(
                                "fn '{}' expects {} argument(s), got {}",
                                name,
                                sig.params.len(),
                                args.len()
                            ),
                            span.clone(),
                            Some(format!(
                                "pass {} argument(s) to fn '{}'",
                                sig.params.len(),
                                name
                            )),
                        );
                    }
                }
            }
            for (pi, u) in used.iter().enumerate() {
                if !u {
                    let pname = param_names
                        .get(pi)
                        .cloned()
                        .unwrap_or_else(|| format!("{}", pi + 1));
                    self.diag(
                        "E_ARITY",
                        format!(
                            "missing argument for parameter '{}' of fn '{}'",
                            pname, name
                        ),
                        span.clone(),
                        Some(format!(
                            "pass {}: <value> to fn '{}'",
                            pname, name
                        )),
                    );
                }
            }
        }
        for (i, a) in args.iter().enumerate() {
            let exp = mapping[i].map(|pi| sig.params[pi].clone());
            let at = self.infer(&a.value, exp.clone());
            if let Some(pi) = mapping[i] {
                let pt = sig.params[pi].clone();
                self.arg_type_mismatch(
                    format!("argument {} of fn '{}'", pi + 1, name),
                    &pt,
                    &at,
                    a.value.span.clone(),
                );
            }
        }
        sig.ret.clone()
    }

    fn call_variant(
        &mut self,
        name: &str,
        args: &[CallArg],
        span: Span,
        expected: Option<TypeExpr>,
    ) -> TypeExpr {
        let (tyname, decl) = match self.variant_lookup(name) {
            Some(v) => v,
            None => return unknown(),
        };
        let field_tys: Vec<TypeExpr> = decl.fields.iter().map(|f| f.ty.clone()).collect();
        let field_names: Vec<Option<String>> =
            decl.fields.iter().map(|f| f.name.clone()).collect();
        let has_named = args.iter().any(|a| a.name.is_some());
        let mut mapping: Vec<Option<usize>> = vec![None; args.len()];
        if !has_named {
            if args.len() != field_tys.len() {
                self.diag(
                    "E_ARITY",
                    format!(
                        "variant '{}' expects {} argument(s), got {}",
                        name,
                        field_tys.len(),
                        args.len()
                    ),
                    span.clone(),
                    Some(format!(
                        "pass {} argument(s) to '{}'",
                        field_tys.len(),
                        name
                    )),
                );
            }
            for i in 0..args.len() {
                if i < field_tys.len() {
                    mapping[i] = Some(i);
                }
            }
        } else {
            let mut used = vec![false; field_tys.len()];
            let mut next_pos = 0usize;
            for (i, a) in args.iter().enumerate() {
                if let Some(an) = &a.name {
                    let pos = field_names
                        .iter()
                        .position(|fn_| fn_.as_deref() == Some(an.as_str()));
                    match pos {
                        Some(pi) if !used[pi] => {
                            used[pi] = true;
                            mapping[i] = Some(pi);
                        }
                        _ => {
                            let cands: BTreeSet<String> = field_names
                                .iter()
                                .filter_map(|n| n.clone())
                                .collect();
                            let sugg = suggest(an, &cands);
                            let msg = match &sugg {
                                Some(s) => format!(
                                    "variant '{}' has no field '{}'; did you mean '{}'?",
                                    name, an, s
                                ),
                                None => format!(
                                    "variant '{}' has no named field '{}'",
                                    name, an
                                ),
                            };
                            let fix = sugg
                                .map(|s| format!("replace '{}' with '{}'", an, &s));
                            self.diag(
                                "E_ARITY",
                                msg,
                                a.value.span.clone(),
                                fix,
                            );
                        }
                    }
                } else {
                    while next_pos < field_tys.len() && used[next_pos] {
                        next_pos += 1;
                    }
                    if next_pos < field_tys.len() {
                        mapping[i] = Some(next_pos);
                        used[next_pos] = true;
                        next_pos += 1;
                    }
                }
            }
        }
        for (i, a) in args.iter().enumerate() {
            let exp = mapping[i].map(|pi| field_tys[pi].clone());
            let at = self.infer(&a.value, exp);
            if let Some(pi) = mapping[i] {
                let ft = field_tys[pi].clone();
                self.arg_type_mismatch(
                    format!("argument {} of variant '{}'", pi + 1, name),
                    &ft,
                    &at,
                    a.value.span.clone(),
                );
            }
        }
        self.variant_instance_type(name, &tyname, &decl, expected.as_ref())
    }

    fn check_arity_range(
        &mut self,
        name: &str,
        mn: usize,
        mx: usize,
        got: usize,
        span: Span,
    ) {
        if got < mn || got > mx {
            let want = if mn == mx {
                format!("{}", mn)
            } else {
                format!("{}..={}", mn, mx)
            };
            self.diag(
                "E_ARITY",
                format!(
                    "'{}' expects {} argument(s), got {}",
                    name, want, got
                ),
                span,
                Some(format!("pass {} argument(s) to '{}'", want, name)),
            );
        }
    }

    fn infer_arg_at(&mut self, args: &[CallArg], i: usize, expected: Option<TypeExpr>) -> TypeExpr {
        match args.get(i) {
            Some(a) => self.infer(&a.value, expected),
            None => unknown(),
        }
    }

    fn infer_callback(
        &mut self,
        args: &[CallArg],
        idx: usize,
        param_tys: Vec<TypeExpr>,
        ret_hint: Option<TypeExpr>,
        span: Span,
    ) -> TypeExpr {
        let expr = match args.get(idx) {
            Some(a) => &a.value,
            None => return unknown(),
        };
        if matches!(expr.kind, ExprKind::Lambda { .. }) {
            let hint = TypeExpr::Fn(
                param_tys,
                Box::new(ret_hint.unwrap_or(TypeExpr::Unknown)),
            );
            return match self.infer(expr, Some(hint)) {
                TypeExpr::Fn(_, r) => (*r).clone(),
                _ => unknown(),
            };
        }
        let t = self.infer(expr, None);
        match t {
            TypeExpr::Fn(ps, r) => {
                for (i, p) in ps.iter().enumerate() {
                    if let Some(want) = param_tys.get(i) {
                        self.arg_type_mismatch(
                            "callback parameter".to_string(),
                            want,
                            p,
                            span.clone(),
                        );
                    }
                }
                (*r).clone()
            }
            TypeExpr::Unknown => unknown(),
            other => {
                self.diag(
                    "E_CALL",
                    format!("expected a function value, got {}", other.display()),
                    expr.span.clone(),
                    Some(format!(
                        "pass a function like fn(x) {{ ... }}, not a {}",
                        other.display()
                    )),
                );
                unknown()
            }
        }
    }

    fn call_builtin(
        &mut self,
        name: &str,
        args: &[CallArg],
        type_args: &[TypeExpr],
        span: Span,
        expected: Option<TypeExpr>,
    ) -> TypeExpr {
        let _ = expected;
        // higher-order builtins
        if is_callback_builtin(name) || name == "spawn" {
            return self.call_higher(name, args, span);
        }
        let (mn, mx) = builtin_arity(name);
        self.check_arity_range(name, mn, mx, args.len(), span.clone());
        let tys: Vec<TypeExpr> = args.iter().map(|a| self.infer(&a.value, None)).collect();
        self.check_builtin_args(name, &tys, args, span.clone());
        if (name == "json.decode" || name == "json_decode") && !type_args.is_empty() {
            return result_of(type_args[0].clone(), error_ty());
        }
        builtin_pure_result(name, &tys)
    }

    fn call_higher(&mut self, name: &str, args: &[CallArg], span: Span) -> TypeExpr {
        match name {
            "spawn" => {
                self.check_arity_range(name, 1, 1, args.len(), span);
                let _ = self.infer_arg_at(args, 0, None);
                for a in args.iter().skip(1) {
                    let _ = self.infer(&a.value, None);
                }
                return unit_ty();
            }
            "map" => {
                self.check_arity_range(name, 2, 2, args.len(), span.clone());
                let lt = self.infer_arg_at(args, 0, None);
                let elem = self.expect_list(&lt, name, args.get(0).map(|a| a.value.span.clone()));
                let cb = self.infer_callback(args, 1, vec![elem], None, span);
                for a in args.iter().skip(2) {
                    let _ = self.infer(&a.value, None);
                }
                return list_of(cb);
            }
            "filter" => {
                self.check_arity_range(name, 2, 2, args.len(), span.clone());
                let lt = self.infer_arg_at(args, 0, None);
                let elem = self.expect_list(&lt, name, args.get(0).map(|a| a.value.span.clone()));
                let cb = self.infer_callback(args, 1, vec![elem.clone()], Some(named("Bool")), span.clone());
                self.check_bool_ret(name, &cb, args.get(1).map(|a| a.value.span.clone()).unwrap_or(span.clone()));
                for a in args.iter().skip(2) {
                    let _ = self.infer(&a.value, None);
                }
                return list_of(elem);
            }
            "any" | "all" => {
                self.check_arity_range(name, 2, 2, args.len(), span.clone());
                let lt = self.infer_arg_at(args, 0, None);
                let elem = self.expect_list(&lt, name, args.get(0).map(|a| a.value.span.clone()));
                let cb = self.infer_callback(args, 1, vec![elem], Some(named("Bool")), span.clone());
                self.check_bool_ret(name, &cb, args.get(1).map(|a| a.value.span.clone()).unwrap_or(span.clone()));
                for a in args.iter().skip(2) {
                    let _ = self.infer(&a.value, None);
                }
                return named("Bool");
            }
            "find" => {
                self.check_arity_range(name, 2, 2, args.len(), span.clone());
                let lt = self.infer_arg_at(args, 0, None);
                let elem = self.expect_list(&lt, name, args.get(0).map(|a| a.value.span.clone()));
                let cb = self.infer_callback(args, 1, vec![elem.clone()], Some(named("Bool")), span.clone());
                self.check_bool_ret(name, &cb, args.get(1).map(|a| a.value.span.clone()).unwrap_or(span.clone()));
                for a in args.iter().skip(2) {
                    let _ = self.infer(&a.value, None);
                }
                return option_of(elem);
            }
            "sort_by" => {
                self.check_arity_range(name, 2, 2, args.len(), span.clone());
                let lt = self.infer_arg_at(args, 0, None);
                let elem = self.expect_list(&lt, name, args.get(0).map(|a| a.value.span.clone()));
                let _ = self.infer_callback(args, 1, vec![elem.clone()], None, span);
                for a in args.iter().skip(2) {
                    let _ = self.infer(&a.value, None);
                }
                return list_of(elem);
            }
            "fold" => {
                self.check_arity_range(name, 3, 3, args.len(), span.clone());
                let lt = self.infer_arg_at(args, 0, None);
                let elem = self.expect_list(&lt, name, args.get(0).map(|a| a.value.span.clone()));
                let init = self.infer_arg_at(args, 1, None);
                let cb = self.infer_callback(
                    args,
                    2,
                    vec![init.clone(), elem],
                    Some(init.clone()),
                    span.clone(),
                );
                if !init.is_unknown() && !cb.is_unknown() && unify(&init, &cb).is_none() {
                    self.diag(
                        "E_TYPE",
                        format!(
                            "fold callback must return the accumulator type {}, got {}",
                            init.display(),
                            cb.display()
                        ),
                        args.get(2).map(|a| a.value.span.clone()).unwrap_or(span),
                        Some(format!(
                            "return a {} from the fold callback",
                            init.display()
                        )),
                    );
                }
                for a in args.iter().skip(3) {
                    let _ = self.infer(&a.value, None);
                }
                return init;
            }
            "reduce" => {
                self.check_arity_range(name, 2, 2, args.len(), span.clone());
                let lt = self.infer_arg_at(args, 0, None);
                let elem = self.expect_list(&lt, name, args.get(0).map(|a| a.value.span.clone()));
                let _ = self.infer_callback(
                    args,
                    1,
                    vec![elem.clone(), elem.clone()],
                    Some(elem.clone()),
                    span,
                );
                for a in args.iter().skip(2) {
                    let _ = self.infer(&a.value, None);
                }
                return elem;
            }
            "zip_with" => {
                self.check_arity_range(name, 3, 3, args.len(), span.clone());
                let l1 = self.infer_arg_at(args, 0, None);
                let e1 = self.expect_list(&l1, name, args.get(0).map(|a| a.value.span.clone()));
                let l2 = self.infer_arg_at(args, 1, None);
                let e2 = self.expect_list(&l2, name, args.get(1).map(|a| a.value.span.clone()));
                let cb = self.infer_callback(args, 2, vec![e1, e2], None, span);
                for a in args.iter().skip(3) {
                    let _ = self.infer(&a.value, None);
                }
                return list_of(cb);
            }
            _ => {}
        }
        unknown()
    }

    fn expect_list(&mut self, t: &TypeExpr, builtin: &str, span: Option<Span>) -> TypeExpr {
        match list_elem(t) {
            Some(e) => e,
            None => {
                self.diag(
                    "E_TYPE",
                    format!(
                        "'{}' expects a List as its first argument, got {}",
                        builtin,
                        t.display()
                    ),
                    span.unwrap_or_else(|| Span::default()),
                    Some(format!(
                        "pass a List<T> to '{}'",
                        builtin
                    )),
                );
                unknown()
            }
        }
    }

    fn check_bool_ret(&mut self, builtin: &str, ret: &TypeExpr, span: Span) {
        if !ret.is_unknown() && !is_bool_ty(ret) {
            self.diag(
                "E_TYPE",
                format!(
                    "'{}' callback must return Bool, got {}",
                    builtin,
                    ret.display()
                ),
                span,
                Some(format!(
                    "return a Bool from the '{}' callback",
                    builtin
                )),
            );
        }
    }

    fn check_builtin_args(
        &mut self,
        name: &str,
        tys: &[TypeExpr],
        args: &[CallArg],
        _span: Span,
    ) {
        let t0 = tys.first().cloned().unwrap_or(TypeExpr::Unknown);
        let t1 = tys.get(1).cloned().unwrap_or(TypeExpr::Unknown);
        let t2 = tys.get(2).cloned().unwrap_or(TypeExpr::Unknown);
        let sp = |i: usize| args.get(i).map(|a| a.value.span.clone()).unwrap_or_default();
        let known = |t: &TypeExpr| !t.is_unknown();
        match name {
            "len" => {
                let ok = matches!(t0.name(), "Text" | "List" | "Map" | "Bytes")
                    || t0.is_unknown();
                if !ok {
                    self.diag(
                        "E_TYPE",
                        format!(
                            "len expects Text, List, Map, or Bytes, got {}",
                            t0.display()
                        ),
                        sp(0),
                        Some("pass a Text, List, Map, or Bytes to len".to_string()),
                    );
                }
            }
            "push" => {
                match list_elem(&t0) {
                    Some(e) => {
                        if known(&e) && known(&t1) && unify(&e, &t1).is_none() {
                            self.diag(
                                "E_TYPE",
                                format!(
                                    "push expects an element of type {}, got {}",
                                    e.display(),
                                    t1.display()
                                ),
                                sp(1),
                                Some(format!(
                                    "push a {} value onto the list",
                                    e.display()
                                )),
                            );
                        }
                    }
                    None => {
                        if known(&t0) {
                            self.diag(
                                "E_TYPE",
                                format!("push expects a List, got {}", t0.display()),
                                sp(0),
                                Some("push onto a List<T>".to_string()),
                            );
                        }
                    }
                }
            }
            "set_at" => {
                match list_elem(&t0) {
                    Some(e) => {
                        if known(&e) && known(&t2) && unify(&e, &t2).is_none() {
                            self.diag(
                                "E_TYPE",
                                format!(
                                    "set_at expects a {} value, got {}",
                                    e.display(),
                                    t2.display()
                                ),
                                sp(2),
                                Some(format!(
                                    "set a {} value with set_at",
                                    e.display()
                                )),
                            );
                        }
                    }
                    None => {
                        if known(&t0) {
                            self.diag(
                                "E_TYPE",
                                format!("set_at expects a List, got {}", t0.display()),
                                sp(0),
                                Some(
                                    "pass a List<T> as the first argument to set_at"
                                        .to_string(),
                                ),
                            );
                        }
                    }
                }
                if known(&t1) && !is_int_ty(&t1) {
                    self.diag(
                        "E_TYPE",
                        format!("set_at index must be Int, got {}", t1.display()),
                        sp(1),
                        Some("pass an Int index to set_at".to_string()),
                    );
                }
            }
            "gui_open" | "gui_begin" | "gui_rect" | "gui_circle" | "gui_text" | "gui_key"
            | "gui_delay" | "gui_tri" | "gui_line" => {
                if let Some(specs) = gui_arg_specs(name) {
                    for (i, (tn, is_int)) in specs.iter().enumerate() {
                        if let Some(t) = tys.get(i) {
                            let bad = if *is_int {
                                known(t) && !is_int_ty(t)
                            } else {
                                known(t) && !is_text_ty(t)
                            };
                            if bad {
                                self.diag(
                                    "E_TYPE",
                                    format!(
                                        "argument {} of '{}' must be {}, got {}",
                                        i + 1,
                                        name,
                                        tn,
                                        t.display()
                                    ),
                                    sp(i),
                                    Some(format!(
                                        "pass {} value for argument {} of '{}'",
                                        if *is_int { "an Int" } else { "a Text" },
                                        i + 1,
                                        name
                                    )),
                                );
                            }
                        }
                    }
                }
            }
            "concat" => {
                let both_text = is_text_ty(&t0) && is_text_ty(&t1);
                let both_list = t0.name() == "List" && t1.name() == "List";
                if known(&t0) && known(&t1) && !both_text && !both_list {
                    self.diag(
                        "E_TYPE",
                        format!(
                            "concat expects two Lists or two Texts, got {} and {}",
                            t0.display(),
                            t1.display()
                        ),
                        sp(0),
                        Some("concat two Lists or two Texts".to_string()),
                    );
                }
            }
            "range" => {
                for (i, t) in tys.iter().enumerate() {
                    if known(t) && !is_int_ty(t) {
                        self.diag(
                            "E_TYPE",
                            format!("range expects Int arguments, got {}", t.display()),
                            sp(i),
                            Some("pass Int bounds to range".to_string()),
                        );
                    }
                }
            }
            "sum" => {
                if let Some(e) = list_elem(&t0) {
                    if known(&e) && !is_numeric_ty(&e) {
                        self.diag(
                            "E_TYPE",
                            format!(
                                "sum expects a List of numbers, got List<{}>",
                                e.display()
                            ),
                            sp(0),
                            Some("sum a List<Int> or List<Float>".to_string()),
                        );
                    }
                } else if known(&t0) {
                    self.diag(
                        "E_TYPE",
                        format!("sum expects a List, got {}", t0.display()),
                        sp(0),
                        Some("sum a List of numbers".to_string()),
                    );
                }
            }
            "min" | "max" => {
                if tys.len() >= 2 {
                    if !comparable_pair(&t0, &t1) {
                        self.diag(
                            "E_TYPE",
                            format!(
                                "'{}' cannot compare {} and {}",
                                name,
                                t0.display(),
                                t1.display()
                            ),
                            sp(0),
                            Some(format!(
                                "compare values of the same type with '{}'",
                                name
                            )),
                        );
                    }
                } else if let Some(e) = list_elem(&t0) {
                    if known(&e) && !comparable_pair(&e, &e) {
                        // unreachable-ish; kept for symmetry
                    }
                } else if known(&t0) {
                    self.diag(
                        "E_TYPE",
                        format!(
                            "'{}' expects a List or two numbers, got {}",
                            name,
                            t0.display()
                        ),
                        sp(0),
                        Some(format!(
                            "pass a List or two numbers to '{}'",
                            name
                        )),
                    );
                }
            }
            "abs" | "sqrt" | "sin" | "cos" | "floor" | "ceil" | "round" => {
                if known(&t0) && !is_numeric_ty(&t0) {
                    self.diag(
                        "E_TYPE",
                        format!("'{}' expects a number, got {}", name, t0.display()),
                        sp(0),
                        Some(format!("pass a number to '{}'", name)),
                    );
                }
            }
            "first" | "last" => {
                if list_elem(&t0).is_none() && known(&t0) {
                    self.diag(
                        "E_TYPE",
                        format!("'{}' expects a List, got {}", name, t0.display()),
                        sp(0),
                        Some(format!("pass a List to '{}'", name)),
                    );
                }
            }
            "is_empty" => {
                let ok = matches!(t0.name(), "List" | "Text" | "Map") || t0.is_unknown();
                if !ok {
                    self.diag(
                        "E_TYPE",
                        format!(
                            "is_empty expects a List, Text, or Map, got {}",
                            t0.display()
                        ),
                        sp(0),
                        Some("pass a List, Text, or Map to is_empty".to_string()),
                    );
                }
            }
            "contains" => {
                if is_text_ty(&t0) && known(&t1) && !is_text_ty(&t1) {
                    self.diag(
                        "E_TYPE",
                        format!("contains on Text expects a Text, got {}", t1.display()),
                        sp(1),
                        Some("check whether the Text contains another Text".to_string()),
                    );
                } else if t0.name() == "List" {
                    if let Some(e) = list_elem(&t0) {
                        if known(&e) && known(&t1) && unify(&e, &t1).is_none() {
                            self.diag(
                                "E_TYPE",
                                format!(
                                    "contains expects an element of type {}, got {}",
                                    e.display(),
                                    t1.display()
                                ),
                                sp(1),
                                Some(format!(
                                    "pass a {} value to contains",
                                    e.display()
                                )),
                            );
                        }
                    }
                }
            }
            "split" => {
                if known(&t0) && !is_text_ty(&t0) {
                    self.diag(
                        "E_TYPE",
                        format!("split expects Text, got {}", t0.display()),
                        sp(0),
                        Some("split a Text value".to_string()),
                    );
                }
                if known(&t1) && !is_text_ty(&t1) {
                    self.diag(
                        "E_TYPE",
                        format!("split expects a Text separator, got {}", t1.display()),
                        sp(1),
                        Some("split by a Text separator".to_string()),
                    );
                }
            }
            "join" => {
                if t0.name() == "List" {
                    if let Some(e) = list_elem(&t0) {
                        if known(&e) && !is_text_ty(&e) {
                            self.diag(
                                "E_TYPE",
                                format!(
                                    "join expects a List<Text>, got List<{}> (convert elements with to_text first)",
                                    e.display()
                                ),
                                sp(0),
                                Some("join a List<Text> with a Text separator".to_string()),
                            );
                        }
                    }
                } else if known(&t0) {
                    self.diag(
                        "E_TYPE",
                        format!("join expects a List, got {}", t0.display()),
                        sp(0),
                        Some("join a List<Text>".to_string()),
                    );
                }
            }
            "reverse" => {
                let ok = matches!(t0.name(), "List" | "Text") || t0.is_unknown();
                if !ok {
                    self.diag(
                        "E_TYPE",
                        format!(
                            "reverse expects a List or Text, got {}",
                            t0.display()
                        ),
                        sp(0),
                        Some("reverse a List or Text".to_string()),
                    );
                }
            }
            "keys" | "values" => {
                if known(&t0) && t0.name() != "Map" {
                    self.diag(
                        "E_TYPE",
                        format!("'{}' expects a Map, got {}", name, t0.display()),
                        sp(0),
                        Some(format!("pass a Map to '{}'", name)),
                    );
                }
            }
            "get" => {
                if let Some((kt, _)) = map_kv(&t0) {
                    if known(&kt) && known(&t1) && unify(&kt, &t1).is_none() {
                        self.diag(
                            "E_TYPE",
                            format!(
                                "get on this Map expects a {} key, got {}",
                                kt.display(),
                                t1.display()
                            ),
                            sp(1),
                            Some(format!("look up a {} key", kt.display())),
                        );
                    }
                } else if t0.name() == "List" {
                    if known(&t1) && !is_int_ty(&t1) {
                        self.diag(
                            "E_TYPE",
                            format!("get on a List expects an Int index, got {}", t1.display()),
                            sp(1),
                            Some("index the List with an Int".to_string()),
                        );
                    }
                } else if known(&t0) {
                    self.diag(
                        "E_TYPE",
                        format!("get expects a Map or List, got {}", t0.display()),
                        sp(0),
                        Some("get from a Map or a List".to_string()),
                    );
                }
            }
            "insert" => {
                if let Some((kt, vt)) = map_kv(&t0) {
                    if known(&kt) && known(&t1) && unify(&kt, &t1).is_none() {
                        self.diag(
                            "E_TYPE",
                            format!(
                                "insert expects a {} key, got {}",
                                kt.display(),
                                t1.display()
                            ),
                            sp(1),
                            Some(format!("insert with a {} key", kt.display())),
                        );
                    }
                    if known(&vt) && known(&t2) && unify(&vt, &t2).is_none() {
                        self.diag(
                            "E_TYPE",
                            format!(
                                "insert expects a {} value, got {}",
                                vt.display(),
                                t2.display()
                            ),
                            sp(2),
                            Some(format!("insert a {} value", vt.display())),
                        );
                    }
                } else if known(&t0) {
                    self.diag(
                        "E_TYPE",
                        format!("insert expects a Map, got {}", t0.display()),
                        sp(0),
                        Some("insert into a Map".to_string()),
                    );
                }
            }
            "text_of_bytes" => {
                if known(&t0) && t0.name() != "Bytes" {
                    self.diag(
                        "E_TYPE",
                        format!("text_of_bytes expects Bytes, got {}", t0.display()),
                        sp(0),
                        Some("pass Bytes to text_of_bytes".to_string()),
                    );
                }
            }
            "bytes_of_text" => {
                if known(&t0) && !is_text_ty(&t0) {
                    self.diag(
                        "E_TYPE",
                        format!("bytes_of_text expects Text, got {}", t0.display()),
                        sp(0),
                        Some("pass Text to bytes_of_text".to_string()),
                    );
                }
            }
            "rand.int" | "rand_int" => {
                if known(&t0) && !is_int_ty(&t0) {
                    self.diag(
                        "E_TYPE",
                        format!("rand.int expects an Int bound, got {}", t0.display()),
                        sp(0),
                        Some("pass an Int bound to rand.int".to_string()),
                    );
                }
            }
            _ => {}
        }
    }
}
