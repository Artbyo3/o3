//! Tree-walking interpreter. Semantics are authoritative here; vm.rs mirrors them.
//! Shared helpers at the top are also used by the VM so both backends agree.
use crate::ast::*;
use crate::value::*;
use std::cell::RefCell;
use std::sync::atomic::{AtomicI64, Ordering as AtomicOrdering};
use std::cmp::Ordering;
use std::collections::HashMap;
use std::rc::Rc;

/// Internal environment: (name, value, mutable).
pub type VEnv = Vec<(String, Value, bool)>;

pub fn unit_value() -> Value {
    Value::Variant { ty: "Unit".into(), name: "Unit".into(), args: vec![], fields: vec![] }
}

pub fn builtin_variant_ty(name: &str) -> Option<&'static str> {
    match name {
        "Ok" | "Err" => Some("Result"),
        "Some" | "None" => Some("Option"),
        "Error" => Some("Error"),
        _ => None,
    }
}

/// Builtin variants that carry no payload and therefore resolve to a real
/// nullary Variant value when used bare (e.g. `let o = None`), rather than
/// to a constructor marker like `Some`/`Ok`/`Error`.
pub fn nullary_builtin_variant(name: &str) -> Option<Value> {
    match name {
        "None" => Some(make_none()),
        _ => None,
    }
}

pub fn is_builtin_name(name: &str) -> bool {
    BUILTIN_NAMES.iter().any(|n| *n == name)
        || is_primitive_builtin(name)
        || is_callback_builtin(name)
        || name == "spawn"
}

pub const NAMESPACES: &[&str] = &["fs", "json", "time", "rand", "net"];

pub fn namespaced_builtin(ns: &str, field: &str) -> Option<String> {
    if !NAMESPACES.contains(&ns) { return None; }
    let full = format!("{}.{}", ns, field);
    if is_builtin_name(&full) { Some(full) } else { None }
}

/// Build a Variant value from positional + named arguments.
pub fn construct_variant(
    ty: &str,
    name: &str,
    decl: Option<&VariantDecl>,
    pos: Vec<Value>,
    named: Vec<(String, Value)>,
) -> Value {
    let mut fields: Vec<(String, Value)> = vec![];
    if let Some(d) = decl {
        for (i, f) in d.fields.iter().enumerate() {
            if let Some(fname) = &f.name {
                if let Some(v) = pos.get(i) { fields.push((fname.clone(), v.clone())); }
            }
        }
    }
    for (n, v) in &named {
        if let Some(e) = fields.iter_mut().find(|(fn_, _)| fn_ == n) { e.1 = v.clone(); }
        else { fields.push((n.clone(), v.clone())); }
    }
    let args = if !pos.is_empty() { pos } else { named.iter().map(|(_, v)| v.clone()).collect() };
    Value::Variant { ty: ty.into(), name: name.into(), args, fields }
}

pub fn nullary_variant(ty: &str, name: &str) -> Value {
    Value::Variant { ty: ty.into(), name: name.into(), args: vec![], fields: vec![] }
}

/// Try to bind `value` against `pat`, appending bindings to `out`.
/// Returns false on mismatch (`out` may then contain partial bindings; discard it).
pub fn pattern_match(pat: &Pattern, value: &Value, out: &mut Vec<(String, Value)>) -> bool {
    match pat {
        Pattern::Wildcard => true,
        Pattern::Var(name) => {
            if name != "_" { out.push((name.clone(), value.clone())); }
            true
        }
        Pattern::Int(i) => values_equal(value, &Value::Int(*i)),
        Pattern::Float(f) => values_equal(value, &Value::Float(*f)),
        Pattern::Bool(b) => values_equal(value, &Value::Bool(*b)),
        Pattern::Text(s) => values_equal(value, &Value::Text(s.clone())),
        Pattern::Variant { name, args } => {
            // A nullary builtin-variant marker (e.g. Builtin("None") produced
            // by name resolution) matches the corresponding nullary pattern.
            if let Value::Builtin(bn) = value {
                return bn == name && args.is_empty();
            }
            let (vname, vargs) = match value {
                Value::Variant { name: vn, args: va, fields, .. } => {
                    let src: Vec<Value> = if !va.is_empty() { va.clone() } else { fields.iter().map(|(_, v)| v.clone()).collect() };
                    (vn.clone(), src)
                }
                _ => return false,
            };
            if &vname != name { return false; }
            if args.len() > vargs.len() { return false; }
            for (p, v) in args.iter().zip(vargs.iter()) {
                if !pattern_match(p, v, out) { return false; }
            }
            true
        }
        Pattern::List(pats) => {
            let xs = match value { Value::List(xs) => xs, _ => return false };
            if xs.len() != pats.len() { return false; }
            for (p, v) in pats.iter().zip(xs.iter()) {
                if !pattern_match(p, v, out) { return false; }
            }
            true
        }
    }
}

pub fn pattern_var_names(pat: &Pattern) -> Vec<String> {
    let mut out = vec![];
    fn collect(p: &Pattern, out: &mut Vec<String>) {
        match p {
            Pattern::Var(n) => { if n != "_" { out.push(n.clone()); } }
            Pattern::Variant { args, .. } => { for a in args { collect(a, out); } }
            Pattern::List(ps) => { for a in ps { collect(a, out); } }
            _ => {}
        }
    }
    collect(pat, &mut out);
    out
}

pub fn field_access(v: &Value, name: &str) -> R<Value> {
    let avail: Vec<String> = match v {
        Value::Record { fields, .. } => fields.iter().map(|(n, _)| n.clone()).collect(),
        Value::Variant { fields, .. } => fields.iter().map(|(n, _)| n.clone()).collect(),
        _ => vec![],
    };
    match v.field(name) {
        Some(val) => Ok(val),
        None => fail(format!(
            "no field '{}' on {} — fix: available fields: {}",
            name,
            v.type_name(),
            if avail.is_empty() { "none".to_string() } else { avail.join(", ") }
        )),
    }
}

pub fn index_access(obj: &Value, idx: &Value) -> R<Value> {
    match obj {
        Value::List(xs) => {
            let i = idx.as_int().ok_or_else(|| Flow::Fail(format!("List index must be Int, got {}", idx.type_name())))?;
            if i < 0 || (i as usize) >= xs.len() {
                return fail(format!("index out of bounds: {} (len {}) — fix: check len before indexing", i, xs.len()));
            }
            Ok(xs[i as usize].clone())
        }
        Value::Text(s) => {
            let i = idx.as_int().ok_or_else(|| Flow::Fail(format!("Text index must be Int, got {}", idx.type_name())))?;
            let chars: Vec<char> = s.chars().collect();
            if i < 0 || (i as usize) >= chars.len() {
                return fail(format!("index out of bounds: {} (len {}) — fix: check len before indexing", i, chars.len()));
            }
            Ok(Value::Text(chars[i as usize].to_string()))
        }
        Value::Bytes(b) => {
            let i = idx.as_int().ok_or_else(|| Flow::Fail(format!("Bytes index must be Int, got {}", idx.type_name())))?;
            if i < 0 || (i as usize) >= b.len() {
                return fail(format!("index out of bounds: {} (len {}) — fix: check len before indexing", i, b.len()));
            }
            Ok(Value::Int(b[i as usize] as i64))
        }
        Value::Map(m) => match m.iter().find(|(k, _)| values_equal(k, idx)) {
            Some((_, v)) => Ok(v.clone()),
            None => fail("key not found in Map — fix: use get() for Option"),
        },
        _ => fail(format!("cannot index {} — fix: index a List, Text, Bytes or Map", obj.type_name())),
    }
}

pub fn for_items(v: &Value) -> R<Vec<Value>> {
    match v {
        Value::List(xs) => Ok(xs.clone()),
        Value::Text(s) => Ok(s.chars().map(|c| Value::Text(c.to_string())).collect()),
        _ => fail(format!("for loop expects a List or Text, got {} — fix: iterate over a List or Text", v.type_name())),
    }
}

pub fn spread_fields(v: &Value) -> R<Vec<(String, Value)>> {
    match v {
        Value::Record { fields, .. } => Ok(fields.clone()),
        Value::Variant { fields, .. } => Ok(fields.clone()),
        _ => fail(format!("cannot spread {} into a Record — fix: spread a Record or Variant value", v.type_name())),
    }
}

pub fn compare_values(a: &Value, b: &Value) -> R<Ordering> {
    match (a, b) {
        _ if matches!(a, Value::Int(_) | Value::Float(_)) && matches!(b, Value::Int(_) | Value::Float(_)) => {
            let x = a.as_float().unwrap_or(0.0);
            let y = b.as_float().unwrap_or(0.0);
            Ok(x.partial_cmp(&y).unwrap_or(Ordering::Equal))
        }
        (Value::Text(x), Value::Text(y)) => Ok(x.cmp(y)),
        (Value::Bool(x), Value::Bool(y)) => Ok(x.cmp(y)),
        _ => fail(format!("cannot compare {} and {}", a.type_name(), b.type_name())),
    }
}

pub fn unary_op(op: &UnOp, v: Value) -> R<Value> {
    match op {
        UnOp::Neg => match v {
            Value::Int(i) => match i.checked_neg() {
                Some(r) => Ok(Value::Int(r)),
                None => fail("integer overflow"),
            },
            Value::Float(f) => Ok(Value::Float(-f)),
            other => fail(format!("cannot negate {} — fix: apply - to a number", other.type_name())),
        },
        UnOp::Not => match v {
            Value::Bool(b) => Ok(Value::Bool(!b)),
            other => fail(format!("! expects Bool, got {} — fix: apply ! to a Bool", other.type_name())),
        },
    }
}

pub fn assign_to_env(env: &mut VEnv, name: &str, v: Value) -> R<()> {
    match env.iter_mut().rev().find(|(n, _, _)| n == name) {
        None => fail(format!("cannot assign to undefined name '{}' — fix: declare it first with let or var", name)),
        Some((_, _, mutable)) if !*mutable => {
            fail(format!("cannot assign to immutable binding '{}' — fix: declare it with var", name))
        }
        Some(e) => { e.1 = v; Ok(()) }
    }
}

/// Does this expression contain a Block anywhere in its subtree? Used as a
/// conservative purity guard: without a Block there can be no Assign
/// statement, so evaluating the expression cannot change any env binding.
pub fn expr_contains_block(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Block(..) => true,
        ExprKind::Int(_) | ExprKind::Float(_) | ExprKind::Bool(_) | ExprKind::Text(_)
        | ExprKind::Var(_) => false,
        ExprKind::Interpolated(parts) => parts.iter().any(|p| match p {
            InterpPart::Lit(_) => false,
            InterpPart::Expr(x) => expr_contains_block(x),
        }),
        ExprKind::List(xs) => xs.iter().any(expr_contains_block),
        ExprKind::MapLit(pairs) => pairs.iter().any(|(k, v)| expr_contains_block(k) || expr_contains_block(v)),
        ExprKind::Binary { left, right, .. } => expr_contains_block(left) || expr_contains_block(right),
        ExprKind::Unary { expr, .. } => expr_contains_block(expr),
        ExprKind::Call { func, args, .. } => {
            expr_contains_block(func) || args.iter().any(|a| expr_contains_block(&a.value))
        }
        ExprKind::Pipe { left, right } => expr_contains_block(left) || expr_contains_block(right),
        ExprKind::If { cond, then, else_ } => {
            expr_contains_block(cond) || expr_contains_block(then)
                || else_.as_ref().map(|x| expr_contains_block(x)).unwrap_or(false)
        }
        ExprKind::Match { scrut, arms } => {
            expr_contains_block(scrut) || arms.iter().any(|a| expr_contains_block(&a.body))
        }
        ExprKind::Field { obj, .. } => expr_contains_block(obj),
        ExprKind::Index { obj, index } => expr_contains_block(obj) || expr_contains_block(index),
        ExprKind::RecordLit { fields, spread, .. } => {
            fields.iter().any(|(_, x)| expr_contains_block(x))
                || spread.as_ref().map(|x| expr_contains_block(x)).unwrap_or(false)
        }
        ExprKind::Lambda { body, .. } => expr_contains_block(body),
        ExprKind::Try(x) | ExprKind::Return(x) | ExprKind::Spawn(x) => expr_contains_block(x),
        ExprKind::For { iter, body, .. } => expr_contains_block(iter) || expr_contains_block(body),
        ExprKind::While { cond, body } => expr_contains_block(cond) || expr_contains_block(body),
    }
}

/// Syntactic shape of the in-place assignment fast path:
/// `target = <op>(target, rest...)` or `target = target |> <op>(rest...)`
/// for op in {set_at, push, insert}, exact arity, all args positional,
/// no type args. Returns the builtin name and the remaining arg exprs
/// (everything after the source-var argument). Shadow/binding checks are
/// the caller's job (they differ between interp runtime env and VM scopes).
pub fn inplace_pattern_shape<'x>(target: &str, value: &'x Expr) -> Option<(&'static str, Vec<&'x Expr>)> {
    fn op_arity(op: &str) -> Option<usize> {
        match op { "set_at" | "insert" => Some(3), "push" => Some(2), _ => None }
    }
    fn check_call<'x>(target: &str, func: &'x Expr, args: &'x [CallArg], type_args: &[TypeExpr], first_is_source: bool) -> Option<(&'static str, Vec<&'x Expr>)> {
        if !type_args.is_empty() { return None; }
        let opname = match &func.kind { ExprKind::Var(n) => n.as_str(), _ => return None };
        let arity = op_arity(opname)?;
        if args.iter().any(|a| a.name.is_some()) { return None; }
        if first_is_source {
            // Call shape: first arg must be exactly Var(target).
            if args.len() != arity { return None; }
            match &args[0].value.kind {
                ExprKind::Var(n) if n == target => {}
                _ => return None,
            }
            let op: &'static str = if opname == "set_at" { "set_at" } else if opname == "push" { "push" } else { "insert" };
            return Some((op, args[1..].iter().map(|a| &a.value).collect()));
        }
        // Pipe shape: source var is the pipe's left side; args.len() == arity-1.
        if args.len() + 1 != arity { return None; }
        let op: &'static str = if opname == "set_at" { "set_at" } else if opname == "push" { "push" } else { "insert" };
        Some((op, args.iter().map(|a| &a.value).collect()))
    }
    match &value.kind {
        ExprKind::Call { func, args, type_args } => check_call(target, func, args, type_args, true),
        ExprKind::Pipe { left, right } => {
            match &left.kind { ExprKind::Var(n) if n == target => {} _ => return None }
            match &right.kind {
                ExprKind::Call { func, args, type_args } => check_call(target, func, args, type_args, false),
                _ => None,
            }
        }
        _ => None,
    }
}

/// In-place `set_at`/`push`/`insert` on the binding `name` in `env`.
/// `args` are the already-evaluated arguments after the source var.
/// Validation order and error messages mirror `call_primitive` exactly,
/// and validation completes before any mutation (and before the
/// mutability check, matching generic assign evaluation order).
pub fn inplace_assign(env: &mut VEnv, name: &str, op: &str, args: &[Value]) -> R<()> {
    let pos = match env.iter().rposition(|(n, _, _)| n == name) {
        Some(p) => p,
        None => return fail(format!("cannot assign to undefined name '{}' — fix: declare it first with let or var", name)),
    };
    // Validate against the current slot value (same order/messages as
    // value::call_primitive), without mutating.
    let idx: i64 = match op {
        "set_at" => {
            let i = args[0].as_int().ok_or_else(|| Flow::Fail("set_at index must be Int".into()))?;
            match &env[pos].1 {
                Value::List(xs) => {
                    if i < 0 || i as usize >= xs.len() {
                        return fail(format!("index out of bounds: {} (list length {}) — fix: check the index against len()", i, xs.len()));
                    }
                }
                _ => return fail("set_at expects List"),
            }
            i
        }
        "push" => {
            match &env[pos].1 { Value::List(_) => {} _ => return fail("push expects List") }
            0
        }
        "insert" => {
            match &env[pos].1 { Value::Map(_) => {} _ => return fail("insert expects Map") }
            0
        }
        _ => return fail(format!("unknown in-place op '{}'", op)),
    };
    if !env[pos].2 {
        return fail(format!("cannot assign to immutable binding '{}' — fix: declare it with var", name));
    }
    match op {
        "set_at" => {
            if let Value::List(xs) = &mut env[pos].1 { xs[idx as usize] = args[1].clone(); }
        }
        "push" => {
            if let Value::List(xs) = &mut env[pos].1 { xs.push(args[0].clone()); }
        }
        "insert" => {
            if let Value::Map(m) = &mut env[pos].1 {
                if let Some(e) = m.iter_mut().find(|(k, _)| values_equal(k, &args[0])) {
                    e.1 = args[1].clone();
                } else {
                    m.push((args[0].clone(), args[1].clone()));
                }
            }
        }
        _ => unreachable!(),
    }
    Ok(())
}

/// `?` on a value: Ok -> inner, Err -> Flow::ErrVal(whole Result), else Fail.
pub fn try_unwrap(v: Value) -> R<Value> {
    if let Value::Variant { ty, name, args, fields } = &v {
        if ty == "Result" && name == "Ok" {
            if let Some(x) = args.first() { return Ok(x.clone()); }
            if let Some((_, x)) = fields.first() { return Ok(x.clone()); }
            return Ok(unit_value());
        }
        if ty == "Result" && name == "Err" { return Err(Flow::ErrVal(v.clone())); }
    }
    fail(format!("? used on non-Result {} — fix: apply ? to a Result value", v.type_name()))
}

/// Bind params from positional + named args. Returns values aligned with `params`.
pub fn bind_params(
    params: &[Param],
    pos: Vec<Value>,
    named: Vec<(String, Value)>,
    label: &str,
) -> R<Vec<Value>> {
    let total = pos.len() + named.len();
    let arity_err = |total: usize| -> Flow {
        Flow::Fail(format!(
            "{} expects {} argument(s), got {} — fix: pass {} argument(s)",
            label,
            params.len(),
            total,
            params.len()
        ))
    };
    if pos.len() > params.len() { return Err(arity_err(total)); }
    let mut vals: Vec<Option<Value>> = vec![None; params.len()];
    for (i, v) in pos.into_iter().enumerate() { vals[i] = Some(v); }
    let mut filled_by_name: Vec<bool> = vals.iter().map(|v| v.is_some()).collect();
    for (n, v) in named {
        match params.iter().position(|p| p.name == n) {
            None => return fail(format!("{} has no parameter '{}' — fix: check the parameter name", label, n)),
            Some(i) => {
                if filled_by_name[i] {
                    return fail(format!("argument '{}' given more than once to {} — fix: pass it once", n, label));
                }
                filled_by_name[i] = true;
                vals[i] = Some(v);
            }
        }
    }
    let mut out = Vec::with_capacity(params.len());
    for v in vals {
        match v { Some(x) => out.push(x), None => return Err(arity_err(total)) }
    }
    Ok(out)
}

fn req_args(name: &str, args: &[Value], need: usize) -> R<()> {
    if args.len() < need {
        return fail(format!("builtin '{}' expects at least {} argument(s), got {}", name, need, args.len()));
    }
    Ok(())
}

pub fn check_primitive_arity(name: &str, args: &[Value]) -> R<()> {
    let min = match name {
        "time.now" | "now" | "rand.float" | "rand_float" | "print" | "print_line" => 0,
        "len" | "sum" | "abs" | "sqrt" | "floor" | "ceil" | "round" | "to_text" | "to_int" | "to_float"
        | "parse_int" | "parse_float" | "first" | "last" | "is_empty" | "trim" | "upper" | "lower"
        | "reverse" | "keys" | "values" | "text_of_bytes" | "bytes_of_text" | "json_encode" | "json.encode"
        | "json_decode" | "json.decode" | "fs.read_text" | "fs.exists" | "rand.int" | "rand_int" | "rand.seed"
        | "net.get" | "exit" | "min" | "max" | "range" => 1,
        "push" | "concat" | "contains" | "split" | "join" | "starts_with" | "ends_with" | "get"
        | "fs.write_text" => 2,
        "insert" => 3,
        _ => return Ok(()),
    };
    req_args(name, args, min)
}

fn expect_list<'x>(v: &'x Value, name: &str) -> R<&'x Vec<Value>> {
    match v { Value::List(xs) => Ok(xs), _ => fail(format!("{} expects a List, got {}", name, v.type_name())) }
}

/// Callback builtins. `call(f, args)` invokes a callback value (backend-specific).
pub fn callback_builtin<F>(name: &str, args: &[Value], call: &mut F) -> R<Value>
where
    F: FnMut(Value, Vec<Value>) -> R<Value>,
{
    match name {
        "map" => {
            req_args(name, args, 2)?;
            let xs = expect_list(&args[0], name)?.clone();
            let f = args[1].clone();
            let mut out = Vec::with_capacity(xs.len());
            for x in xs { out.push(call(f.clone(), vec![x])?); }
            Ok(Value::List(out))
        }
        "filter" => {
            req_args(name, args, 2)?;
            let xs = expect_list(&args[0], name)?.clone();
            let f = args[1].clone();
            let mut out = vec![];
            for x in xs {
                if call(f.clone(), vec![x.clone()])?.truthy()? { out.push(x); }
            }
            Ok(Value::List(out))
        }
        "fold" | "reduce" => {
            if name == "reduce" && args.len() == 2 {
                let xs = expect_list(&args[0], name)?.clone();
                if xs.is_empty() {
                    return fail("reduce of empty List — fix: use fold with an initial value");
                }
                let f = args[1].clone();
                let mut acc = xs[0].clone();
                for x in &xs[1..] { acc = call(f.clone(), vec![acc, x.clone()])?; }
                return Ok(acc);
            }
            req_args(name, args, 3)?;
            let xs = expect_list(&args[0], name)?.clone();
            let f = args[2].clone();
            let mut acc = args[1].clone();
            for x in xs { acc = call(f.clone(), vec![acc, x])?; }
            Ok(acc)
        }
        "any" => {
            req_args(name, args, 2)?;
            let xs = expect_list(&args[0], name)?.clone();
            let f = args[1].clone();
            for x in xs {
                if call(f.clone(), vec![x])?.truthy()? { return Ok(Value::Bool(true)); }
            }
            Ok(Value::Bool(false))
        }
        "all" => {
            req_args(name, args, 2)?;
            let xs = expect_list(&args[0], name)?.clone();
            let f = args[1].clone();
            for x in xs {
                if !call(f.clone(), vec![x])?.truthy()? { return Ok(Value::Bool(false)); }
            }
            Ok(Value::Bool(true))
        }
        "find" => {
            req_args(name, args, 2)?;
            let xs = expect_list(&args[0], name)?.clone();
            let f = args[1].clone();
            for x in xs {
                if call(f.clone(), vec![x.clone()])?.truthy()? { return Ok(make_some(x)); }
            }
            Ok(make_none())
        }
        "sort_by" => {
            req_args(name, args, 2)?;
            let xs = expect_list(&args[0], name)?.clone();
            let f = args[1].clone();
            let mut pairs: Vec<(Value, Value)> = vec![];
            for x in xs { let k = call(f.clone(), vec![x.clone()])?; pairs.push((x, k)); }
            let err: RefCell<Option<Flow>> = RefCell::new(None);
            pairs.sort_by(|a, b| match compare_values(&a.1, &b.1) {
                Ok(o) => o,
                Err(e) => { *err.borrow_mut() = Some(e); Ordering::Equal }
            });
            if let Some(e) = err.into_inner() { return Err(e); }
            Ok(Value::List(pairs.into_iter().map(|(x, _)| x).collect()))
        }
        "zip_with" => {
            req_args(name, args, 3)?;
            let a = expect_list(&args[0], name)?.clone();
            let b = expect_list(&args[1], name)?.clone();
            let f = args[2].clone();
            let mut out = vec![];
            for (x, y) in a.iter().zip(b.iter()) { out.push(call(f.clone(), vec![x.clone(), y.clone()])?); }
            Ok(Value::List(out))
        }
        _ => fail(format!("unknown callback builtin '{}'", name)),
    }
}

// ---------- JSON decode with type-directed conversion ----------

pub fn json_convert(decoded: Value, type_args: &[TypeExpr], types: &HashMap<String, TypeDecl>) -> Value {
    if type_args.is_empty() { return decoded; }
    match &decoded {
        Value::Variant { ty, name, args, .. } if ty == "Result" && name == "Ok" => {
            let inner = args.first().cloned().unwrap_or_else(unit_value);
            match convert_json_value(inner, &type_args[0], types) {
                Ok(v) => make_ok(v),
                Err(m) => make_err(m),
            }
        }
        _ => decoded,
    }
}

fn convert_json_value(v: Value, ty: &TypeExpr, types: &HashMap<String, TypeDecl>) -> Result<Value, String> {
    let (name, targs) = match ty {
        TypeExpr::Named(n, a) => (n.as_str(), a.as_slice()),
        _ => return Ok(v),
    };
    match name {
        "Int" => Ok(match v { Value::Float(f) => Value::Int(f as i64), other => other }),
        "Float" => Ok(match v { Value::Int(i) => Value::Float(i as f64), other => other }),
        "Text" | "Bool" => Ok(v),
        "Bytes" => Ok(match v { Value::Text(s) => Value::Bytes(s.into_bytes()), other => other }),
        "Unit" => Ok(unit_value()),
        "List" => {
            if targs.len() == 1 {
                if let Value::List(xs) = &v {
                    let mut out = vec![];
                    for x in xs { out.push(convert_json_value(x.clone(), &targs[0], types)?); }
                    return Ok(Value::List(out));
                }
            }
            Ok(v)
        }
        "Map" => {
            if targs.len() == 2 {
                if let Value::Map(m) = &v {
                    let mut out = vec![];
                    for (k, val) in m { out.push((k.clone(), convert_json_value(val.clone(), &targs[1], types)?)); }
                    return Ok(Value::Map(out));
                }
            }
            Ok(v)
        }
        "Option" => {
            if targs.len() == 1 {
                return match v {
                    Value::Variant { ty, name, args, .. } if ty == "Option" && name == "None" => Ok(make_none()),
                    Value::Variant { ty, name, args, .. } if ty == "Option" && name == "Some" => {
                        let inner = args.into_iter().next().unwrap_or_else(unit_value);
                        Ok(make_some(convert_json_value(inner, &targs[0], types)?))
                    }
                    other => Ok(make_some(convert_json_value(other, &targs[0], types)?)),
                };
            }
            Ok(v)
        }
        "Result" => {
            if !targs.is_empty() {
                return match v {
                    Value::Variant { ty, name, args, .. } if ty == "Result" && name == "Ok" => {
                        let inner = args.into_iter().next().unwrap_or_else(unit_value);
                        Ok(make_ok(convert_json_value(inner, &targs[0], types)?))
                    }
                    Value::Variant { ty, name, args, .. } if ty == "Result" && name == "Err" => Ok(Value::Variant {
                        ty: "Result".into(), name: "Err".into(),
                        args: args.into_iter().map(|a| {
                            if targs.len() > 1 { convert_json_value(a.clone(), &targs[1], types).unwrap_or_else(|_| a) } else { a }
                        }).collect(),
                        fields: vec![],
                    }),
                    other => Ok(make_ok(convert_json_value(other, &targs[0], types)?)),
                };
            }
            Ok(v)
        }
        _ => {
            if let Some(decl) = types.get(name) {
                match &decl.kind {
                    TypeKind::Record(fields) => {
                        if let Value::Map(pairs) = &v {
                            let mut out: Vec<(String, Value)> = vec![];
                            for (fname, fty) in fields {
                                match pairs.iter().find(|(k, _)| matches!(k, Value::Text(s) if *s == *fname)) {
                                    Some((_, fv)) => out.push((fname.clone(), convert_json_value(fv.clone(), fty, types)?)),
                                    None => return Err(format!("missing field '{}' in JSON for type {}", fname, name)),
                                }
                            }
                            return Ok(Value::Record { ty: name.into(), fields: out });
                        }
                        return Ok(v);
                    }
                    TypeKind::Variant(variants) => return convert_variant_json(v, name, variants, types),
                }
            }
            Ok(v)
        }
    }
}

fn convert_variant_payload(decl: &VariantDecl, tyname: &str, payload: Value, types: &HashMap<String, TypeDecl>) -> Result<Value, String> {
    if decl.fields.is_empty() {
        return Ok(nullary_variant(tyname, &decl.name));
    }
    if decl.fields.len() == 1 {
        let f = &decl.fields[0];
        let cv = convert_json_value(payload, &f.ty, types)?;
        let fields = match &f.name {
            Some(n) => vec![(n.clone(), cv.clone())],
            None => vec![],
        };
        return Ok(Value::Variant { ty: tyname.into(), name: decl.name.clone(), args: vec![cv], fields });
    }
    match payload {
        Value::Map(pairs) => {
            let mut args: Vec<Value> = vec![];
            let mut fields: Vec<(String, Value)> = vec![];
            for f in &decl.fields {
                let cv = match &f.name {
                    Some(n) => match pairs.iter().find(|(k, _)| matches!(k, Value::Text(s) if *s == *n)) {
                        Some((_, fv)) => convert_json_value(fv.clone(), &f.ty, types)?,
                        None => return Err(format!("missing field '{}' in JSON for variant {}", n, decl.name)),
                    },
                    None => return Err(format!("missing field in JSON for variant {}", decl.name)),
                };
                if let Some(n) = &f.name { fields.push((n.clone(), cv.clone())); }
                args.push(cv);
            }
            Ok(Value::Variant { ty: tyname.into(), name: decl.name.clone(), args, fields })
        }
        Value::List(xs) => {
            if xs.len() != decl.fields.len() {
                return Err(format!("JSON array length mismatch for variant {}", decl.name));
            }
            let mut args = vec![];
            let mut fields = vec![];
            for (f, x) in decl.fields.iter().zip(xs.iter()) {
                let cv = convert_json_value(x.clone(), &f.ty, types)?;
                if let Some(n) = &f.name { fields.push((n.clone(), cv.clone())); }
                args.push(cv);
            }
            Ok(Value::Variant { ty: tyname.into(), name: decl.name.clone(), args, fields })
        }
        other => Ok(other),
    }
}

fn convert_variant_json(v: Value, tyname: &str, variants: &[VariantDecl], types: &HashMap<String, TypeDecl>) -> Result<Value, String> {
    match &v {
        Value::Text(s) => {
            if let Some(d) = variants.iter().find(|d| &d.name == s) {
                let name = d.name.clone();
                let fields: Vec<(String, Value)> = d.fields.iter().filter_map(|f| f.name.clone().map(|n| (n, unit_value()))).collect();
                // Nullary-by-name: only sensible for fieldless variants; keep declared names out if there are fields.
                let _ = fields;
                return Ok(if d.fields.is_empty() { nullary_variant(tyname, &name) } else { Value::Variant { ty: tyname.into(), name, args: vec![], fields: vec![] } });
            }
            if variants.len() == 1 && variants[0].fields.len() == 1 {
                return convert_variant_payload(&variants[0], tyname, v, types);
            }
            Ok(v)
        }
        Value::Map(pairs) => {
            if pairs.len() == 1 {
                if let (Value::Text(k), payload) = (&pairs[0].0, pairs[0].1.clone()) {
                    if let Some(d) = variants.iter().find(|d| &d.name == k) {
                        let d = d.clone();
                        return convert_variant_payload(&d, tyname, payload, types);
                    }
                }
            }
            // Bare fields map (what json_encode produces for a named-field
            // variant): pick the variant whose named fields exactly match
            // the map keys and build it field by field.
            let keys: Vec<String> = pairs.iter().filter_map(|(k, _)| match k {
                Value::Text(s) => Some(s.clone()),
                _ => None,
            }).collect();
            if keys.len() == pairs.len() && !keys.is_empty() {
                let matched = variants.iter().find(|d| {
                    !d.fields.is_empty()
                        && d.fields.len() == keys.len()
                        && d.fields.iter().all(|f| match &f.name {
                            Some(n) => keys.contains(n),
                            None => false,
                        })
                }).cloned();
                if let Some(d) = matched {
                    let mut args: Vec<Value> = vec![];
                    let mut fields: Vec<(String, Value)> = vec![];
                    for f in &d.fields {
                        let n = f.name.clone().unwrap_or_default();
                        let fv = pairs.iter().find(|(k, _)| matches!(k, Value::Text(s) if *s == n))
                            .map(|(_, v)| v.clone());
                        match fv {
                            Some(fv) => {
                                let cv = convert_json_value(fv, &f.ty, types)?;
                                if f.name.is_some() { fields.push((n, cv.clone())); }
                                args.push(cv);
                            }
                            None => return Err(format!("missing field '{}' in JSON for variant {}", n, d.name)),
                        }
                    }
                    return Ok(Value::Variant { ty: tyname.into(), name: d.name.clone(), args, fields });
                }
            }
            if variants.len() == 1 {
                let d = variants[0].clone();
                return convert_variant_payload(&d, tyname, v, types);
            }
            Ok(v)
        }
        Value::List(xs) => {
            if variants.len() == 1 {
                let d = variants[0].clone();
                if d.fields.len() == xs.len() || d.fields.len() == 1 {
                    return convert_variant_payload(&d, tyname, v, types);
                }
            }
            Ok(v)
        }
        Value::Variant { .. } => Ok(v),
        _ => {
            if variants.len() == 1 && variants[0].fields.len() == 1 {
                let d = variants[0].clone();
                return convert_variant_payload(&d, tyname, v, types);
            }
            Ok(v)
        }
    }
}

// ---------- Interpreter ----------

#[allow(dead_code)] // `prog` is part of the required public API shape.
pub struct Interpreter {
    pub prog: Program,
    pub types: HashMap<String, TypeDecl>,
    pub variants: HashMap<String, (String, VariantDecl)>,
    pub fns: HashMap<String, FnDecl>,
    spawn_counter: AtomicI64,
}

impl Interpreter {
    pub fn new(prog: Program) -> Self {
        let types = prog.type_map();
        let variants = prog.variant_map();
        let fns = prog.fn_map();
        Self { prog, types, variants, fns, spawn_counter: AtomicI64::new(0) }
    }

    fn next_spawn_id(&self) -> i64 {
        self.spawn_counter.fetch_add(1, AtomicOrdering::Relaxed) + 1
    }

    /// Run `f` on a thread with a large stack: tree-walking evaluation recurses
    /// in Rust, and the main thread's default stack is too small in debug builds.
    /// `T` may be !Send (results hold Rc closures), so it travels back through
    /// a pointer slot that only the worker writes and only this thread reads
    /// after joining it.
    fn on_big_stack<T>(&self, f: impl FnOnce(&Self) -> T + Send) -> T {
        struct SlotPtr<T>(*mut T);
        unsafe impl<T> Send for SlotPtr<T> {}
        unsafe impl<T> Sync for SlotPtr<T> {}
        let mut slot: Option<T> = None;
        let slot_ptr = SlotPtr(&mut slot as *mut Option<T>);
        std::thread::scope(|s| {
            let handle = std::thread::Builder::new()
                .stack_size(512 << 20)
                .spawn_scoped(s, || {
                    let sp = &slot_ptr;
                    let r = f(self);
                    // SAFETY: scoped thread is joined below before `slot` is read.
                    unsafe { *sp.0 = Some(r); }
                })
                .expect("failed to spawn big-stack thread");
            match handle.join() {
                Ok(()) => {}
                Err(p) => std::panic::resume_unwind(p),
            }
        });
        slot.expect("big-stack worker produced no result")
    }

    pub fn run_main(&self) -> Result<Value, String> {
        self.on_big_stack(|this| this.call_fn_big("main", vec![]))
    }

    #[allow(dead_code)] // required public API (main.rs drives run_main)
    pub fn call_fn(&self, name: &str, args: Vec<Value>) -> Result<Value, String> {
        // `args` cannot cross the thread boundary by value or reference
        // (`Value` contains Rc). Pass a raw pointer instead; the worker clones
        // the vec while this thread blocks in scope + join, so the pointee is
        // exclusively accessed by the worker and outlives it.
        struct ArgsPtr(*mut Vec<Value>);
        unsafe impl Send for ArgsPtr {}
        unsafe impl Sync for ArgsPtr {}
        let ptr = ArgsPtr(&args as *const Vec<Value> as *mut Vec<Value>);
        self.on_big_stack(|this| {
            let ap = &ptr;
            let args_clone = unsafe { (*ap.0).clone() };
            this.call_fn_big(name, args_clone)
        })
    }

    fn call_fn_big(&self, name: &str, args: Vec<Value>) -> Result<Value, String> {
        if !self.fns.contains_key(name) {
            if name == "main" {
                return Err("no fn main() found — fix: add `fn main() { ... }`".into());
            }
            return Err(format!("no such fn '{}' found — fix: define it at top level", name));
        }
        match self.call_value(Value::UserFn(name.into()), args, vec![], &[]) {
            Ok(v) => Ok(v),
            Err(Flow::Fail(m)) => Err(m),
            Err(Flow::Return(v)) => Ok(v),
            Err(Flow::ErrVal(v)) => Ok(v),
        }
    }

    pub fn eval_expr(&self, e: &Expr, env: &mut Env) -> Result<Value, String> {
        // SAFETY: `env` is only touched by the worker thread while this thread
        // blocks in `thread::scope` + join; the mutable borrow cannot be
        // accessed concurrently and outlives the worker.
        struct EnvPtr(*mut Env);
        unsafe impl Send for EnvPtr {}
        unsafe impl Sync for EnvPtr {}
        let ptr = EnvPtr(env as *mut Env);
        self.on_big_stack(|this| {
            let ep = &ptr;
            let env2 = unsafe { &mut *ep.0 };
            this.eval_expr_big(e, env2)
        })
    }

    fn eval_expr_big(&self, e: &Expr, env: &mut Env) -> Result<Value, String> {
        let mut venv: VEnv = env.iter().map(|(n, v)| (n.clone(), v.clone(), false)).collect();
        let r = match &e.kind {
            ExprKind::Block(stmts, tail) => self.eval_block_inner(stmts, tail, &mut venv),
            _ => self.eval_inner(e, &mut venv),
        };
        *env = venv.iter().map(|(n, v, _)| (n.clone(), v.clone())).collect();
        match r {
            Ok(v) => Ok(v),
            Err(Flow::Fail(m)) => Err(m),
            Err(Flow::Return(v)) => Ok(v),
            Err(Flow::ErrVal(v)) => Ok(v),
        }
    }

    fn resolve_var(&self, name: &str, env: &VEnv) -> R<Value> {
        if let Some((_, v, _)) = env.iter().rev().find(|(n, _, _)| n == name) {
            return Ok(v.clone());
        }
        if self.fns.contains_key(name) { return Ok(Value::UserFn(name.into())); }
        if let Some((ty, _decl)) = self.variants.get(name) {
            return Ok(nullary_variant(ty, name));
        }
        if let Some(v) = nullary_builtin_variant(name) { return Ok(v); }
        if builtin_variant_ty(name).is_some() { return Ok(Value::Builtin(name.into())); }
        if is_builtin_name(name) { return Ok(Value::Builtin(name.into())); }
        fail(format!("unknown name '{}' — fix: define it or check the spelling", name))
    }

    fn eval_args(&self, args: &[CallArg], env: &mut VEnv) -> R<(Vec<Value>, Vec<(String, Value)>)> {
        let mut pos = vec![];
        let mut named = vec![];
        for a in args {
            let v = self.eval_inner(&a.value, env)?;
            match &a.name {
                Some(n) => named.push((n.clone(), v)),
                None => pos.push(v),
            }
        }
        Ok((pos, named))
    }

    fn eval_call(&self, func: &Expr, args: &[CallArg], type_args: &[TypeExpr], env: &mut VEnv) -> R<Value> {
        // Namespaced builtin: fs.read_text(...), json.decode(...), ...
        if let ExprKind::Field { obj, name } = &func.kind {
            if let ExprKind::Var(ns) = &obj.kind {
                let shadowed = env.iter().any(|(n, _, _)| n == ns);
                if !shadowed {
                    if let Some(full) = namespaced_builtin(ns, name) {
                        let (pos, named) = self.eval_args(args, env)?;
                        return self.call_value(Value::Builtin(full), pos, named, type_args);
                    }
                }
            }
        }
        // Variant constructor callee (unless shadowed by a local or a top-level fn).
        if let ExprKind::Var(name) = &func.kind {
            let shadowed = env.iter().any(|(n, _, _)| n == name);
            if !shadowed && !self.fns.contains_key(name) {
                if let Some((ty, decl)) = self.variants.get(name).cloned() {
                    let (pos, named) = self.eval_args(args, env)?;
                    return Ok(construct_variant(&ty, name, Some(&decl), pos, named));
                }
                if let Some(ty) = builtin_variant_ty(name) {
                    let (pos, named) = self.eval_args(args, env)?;
                    return Ok(construct_variant(ty, name, None, pos, named));
                }
            }
        }
        let callee = self.eval_inner(func, env)?;
        let (pos, named) = self.eval_args(args, env)?;
        self.call_value(callee, pos, named, type_args)
    }

    fn call_value(
        &self,
        callee: Value,
        pos: Vec<Value>,
        named: Vec<(String, Value)>,
        type_args: &[TypeExpr],
    ) -> R<Value> {
        match callee {
            Value::UserFn(name) => {
                let decl = match self.fns.get(&name) {
                    Some(d) => d.clone(),
                    None => return fail(format!("unknown function '{}' — fix: define it at top level", name)),
                };
                let label = format!("function '{}'", name);
                let vals = bind_params(&decl.params, pos, named, &label)?;
                let mut venv: VEnv = decl.params.iter().zip(vals.into_iter()).map(|(p, v)| (p.name.clone(), v, false)).collect();
                match self.eval_inner(&decl.body, &mut venv) {
                    Ok(v) => Ok(v),
                    Err(Flow::Return(v)) => Ok(v),
                    Err(Flow::ErrVal(v)) => Ok(v),
                    Err(f @ Flow::Fail(_)) => Err(f),
                }
            }
            Value::Closure(rc) => {
                let label = "function '<closure>'".to_string();
                let vals = bind_params(&rc.params, pos, named, &label)?;
                let mut venv: VEnv = rc.env.iter().map(|(n, v)| (n.clone(), v.clone(), false)).collect();
                for (p, v) in rc.params.iter().zip(vals.into_iter()) {
                    venv.push((p.name.clone(), v, false));
                }
                match self.eval_inner(&rc.body, &mut venv) {
                    Ok(v) => Ok(v),
                    Err(Flow::Return(v)) => Ok(v),
                    Err(Flow::ErrVal(v)) => Ok(v),
                    Err(f @ Flow::Fail(_)) => Err(f),
                }
            }
            Value::Builtin(name) => {
                if name == "spawn" {
                    let mut all = pos;
                    all.extend(named.into_iter().map(|(_, v)| v));
                    if all.is_empty() {
                        return fail("spawn expects a function — fix: pass a function to spawn");
                    }
                    let target = all.into_iter().next().unwrap();
                    let id = self.next_spawn_id();
                    let _ = self.call_value(target, vec![], vec![], &[])?;
                    return Ok(Value::Int(id));
                }
                if let Some(ty) = builtin_variant_ty(&name) {
                    return Ok(construct_variant(ty, &name, None, pos, named));
                }
                let mut all = pos;
                all.extend(named.into_iter().map(|(_, v)| v));
                if is_callback_builtin(&name) {
                    let mut interp_call = |f: Value, a: Vec<Value>| self.call_value(f, a, vec![], &[]);
                    return callback_builtin(&name, &all, &mut interp_call);
                }
                if (name == "json.decode" || name == "json_decode") && !type_args.is_empty() {
                    check_primitive_arity("json_decode", &all)?;
                    let decoded = call_primitive("json_decode", all)?;
                    return Ok(json_convert(decoded, type_args, &self.types));
                }
                check_primitive_arity(&name, &all)?;
                call_primitive(&name, all)
            }
            other => fail(format!("cannot call {} — fix: call a function value", other.type_name())),
        }
    }

    fn eval_block_inner(&self, stmts: &[Stmt], tail: &Option<Box<Expr>>, env: &mut VEnv) -> R<Value> {
        for s in stmts {
            match &s.kind {
                StmtKind::Let { name, mutable, value, .. } => {
                    let v = self.eval_inner(value, env)?;
                    env.push((name.clone(), v, *mutable));
                }
                StmtKind::Assign { name, value } => {
                    // In-place fast path for `x = set_at/push/insert(x, ...)`:
                    // evaluate the remaining args first (closures created
                    // during evaluation still snapshot the old x), then
                    // mutate the binding slot. Falls back to generic
                    // evaluation whenever the shape, shadowing, or the
                    // target binding doesn't match exactly.
                    let fast = inplace_pattern_shape(name, value).filter(|(op, _)| {
                        !env.iter().any(|(n, _, _)| n == *op)
                            && !self.fns.contains_key(*op)
                            && !self.variants.contains_key(*op)
                            && env.iter().any(|(n, _, _)| n == name)
                    });
                    match fast {
                        Some((op, rest)) => {
                            let mut vals = vec![];
                            for a in rest { vals.push(self.eval_inner(a, env)?); }
                            inplace_assign(env, name, op, &vals)?;
                        }
                        None => {
                            let v = self.eval_inner(value, env)?;
                            assign_to_env(env, name, v)?;
                        }
                    }
                }
                StmtKind::Expr(e) => { self.eval_inner(e, env)?; }
            }
        }
        match tail {
            Some(e) => self.eval_inner(e, env),
            None => Ok(unit_value()),
        }
    }

    fn eval_inner(&self, e: &Expr, env: &mut VEnv) -> R<Value> {
        match &e.kind {
            ExprKind::Int(i) => Ok(Value::Int(*i)),
            ExprKind::Float(f) => Ok(Value::Float(*f)),
            ExprKind::Bool(b) => Ok(Value::Bool(*b)),
            ExprKind::Text(s) => Ok(Value::Text(s.clone())),
            ExprKind::Interpolated(parts) => {
                let mut out = String::new();
                for p in parts {
                    match p {
                        InterpPart::Lit(s) => out.push_str(s),
                        InterpPart::Expr(ex) => { out.push_str(&self.eval_inner(ex, env)?.display()); }
                    }
                }
                Ok(Value::Text(out))
            }
            ExprKind::List(xs) => {
                let mut out = vec![];
                for x in xs { out.push(self.eval_inner(x, env)?); }
                Ok(Value::List(out))
            }
            ExprKind::MapLit(pairs) => {
                let mut out = vec![];
                for (k, v) in pairs {
                    let kv = self.eval_inner(k, env)?;
                    let vv = self.eval_inner(v, env)?;
                    out.push((kv, vv));
                }
                Ok(Value::Map(out))
            }
            ExprKind::Var(name) => self.resolve_var(name, env),
            ExprKind::Block(stmts, tail) => {
                let checkpoint = env.len();
                let r = self.eval_block_inner(stmts, tail, env);
                env.truncate(checkpoint);
                r
            }
            ExprKind::Binary { op, left, right } => {
                match op {
                    BinOp::And => {
                        let l = self.eval_inner(left, env)?;
                        if !l.truthy()? { return Ok(Value::Bool(false)); }
                        let r = self.eval_inner(right, env)?;
                        Ok(Value::Bool(r.truthy()?))
                    }
                    BinOp::Or => {
                        let l = self.eval_inner(left, env)?;
                        if l.truthy()? { return Ok(Value::Bool(true)); }
                        let r = self.eval_inner(right, env)?;
                        Ok(Value::Bool(r.truthy()?))
                    }
                    _ => {
                        let l = self.eval_inner(left, env)?;
                        let r = self.eval_inner(right, env)?;
                        arith(op, l, r)
                    }
                }
            }
            ExprKind::Unary { op, expr } => {
                let v = self.eval_inner(expr, env)?;
                unary_op(op, v)
            }
            ExprKind::Call { func, args, type_args } => self.eval_call(func, args, type_args, env),
            ExprKind::Pipe { left, right } => {
                let call = pipe_to_call((**left).clone(), (**right).clone());
                self.eval_inner(&call, env)
            }
            ExprKind::If { cond, then, else_ } => {
                let c = self.eval_inner(cond, env)?;
                if c.truthy()? {
                    self.eval_inner(then, env)
                } else if let Some(el) = else_ {
                    self.eval_inner(el, env)
                } else {
                    Ok(unit_value())
                }
            }
            ExprKind::Match { scrut, arms } => {
                let sv = self.eval_inner(scrut, env)?;
                for arm in arms {
                    let checkpoint = env.len();
                    let mut bindings: Vec<(String, Value)> = vec![];
                    if pattern_match(&arm.pattern, &sv, &mut bindings) {
                        for (n, v) in bindings { env.push((n, v, false)); }
                        let r = self.eval_inner(&arm.body, env);
                        env.truncate(checkpoint);
                        return r;
                    }
                }
                fail("non-exhaustive match at runtime — fix: add a wildcard arm `_`")
            }
            ExprKind::Field { obj, name } => {
                if let ExprKind::Var(ns) = &obj.kind {
                    let shadowed = env.iter().any(|(n, _, _)| n == ns);
                    if !shadowed {
                        if let Some(full) = namespaced_builtin(ns, name) {
                            return Ok(Value::Builtin(full));
                        }
                    }
                }
                let ov = self.eval_inner(obj, env)?;
                field_access(&ov, name)
            }
            ExprKind::Index { obj, index } => {
                // Fast path for `<var>[<block-free index>]`: loading the var
                // would clone the whole collection, but with no Block in the
                // index subtree the binding cannot change while the index is
                // evaluated, so read the slot by reference afterwards and
                // clone only the indexed element (inside index_access).
                if let ExprKind::Var(vname) = &obj.kind {
                    if !expr_contains_block(index) && env.iter().any(|(n, _, _)| n == vname) {
                        let iv = self.eval_inner(index, env)?;
                        let slot = env.iter().rev().find(|(n, _, _)| n == vname)
                            .map(|(_, v, _)| v)
                            .expect("binding checked above; block-free index cannot remove it");
                        return index_access(slot, &iv);
                    }
                }
                let ov = self.eval_inner(obj, env)?;
                let iv = self.eval_inner(index, env)?;
                index_access(&ov, &iv)
            }
            ExprKind::RecordLit { ty, fields, spread } => {
                let tyname = ty.clone().unwrap_or_else(|| "Anonymous".to_string());
                let mut out: Vec<(String, Value)> = vec![];
                if let Some(sp) = spread {
                    let base = self.eval_inner(sp, env)?;
                    out = spread_fields(&base)?;
                }
                for (fname, fexpr) in fields {
                    let fv = self.eval_inner(fexpr, env)?;
                    if let Some(slot) = out.iter_mut().find(|(n, _)| n == fname) {
                        slot.1 = fv;
                    } else {
                        out.push((fname.clone(), fv));
                    }
                }
                Ok(Value::Record { ty: tyname, fields: out })
            }
            ExprKind::Lambda { params, body, effects } => {
                let snapshot: Vec<(String, Value)> = env.iter().map(|(n, v, _)| (n.clone(), v.clone())).collect();
                Ok(Value::Closure(Rc::new(ClosureVal {
                    params: params.clone(),
                    body: (**body).clone(),
                    env: snapshot,
                    effects: effects.clone(),
                })))
            }
            ExprKind::Try(inner) => {
                let v = self.eval_inner(inner, env)?;
                try_unwrap(v)
            }
            ExprKind::For { var, iter, body } => {
                let iv = self.eval_inner(iter, env)?;
                let items = for_items(&iv)?;
                for item in items {
                    let checkpoint = env.len();
                    env.push((var.clone(), item, false));
                    let r = self.eval_inner(body, env);
                    env.truncate(checkpoint);
                    r?;
                }
                Ok(unit_value())
            }
            ExprKind::While { cond, body } => {
                loop {
                    let c = self.eval_inner(cond, env)?;
                    if !c.truthy()? { break; }
                    let checkpoint = env.len();
                    let r = self.eval_inner(body, env);
                    env.truncate(checkpoint);
                    r?;
                }
                Ok(unit_value())
            }
            ExprKind::Return(inner) => {
                let v = self.eval_inner(inner, env)?;
                Err(Flow::Return(v))
            }
            ExprKind::Spawn(inner) => {
                let id = self.next_spawn_id();
                match &inner.kind {
                    ExprKind::Call { .. } => { self.eval_inner(inner, env)?; }
                    _ => {
                        let f = self.eval_inner(inner, env)?;
                        self.call_value(f, vec![], vec![], &[])?;
                    }
                }
                Ok(Value::Int(id))
            }
        }
    }
}

#[allow(dead_code)]
pub fn run_program(prog: Program, _backend: &str) -> Result<Value, String> {
    let i = Interpreter::new(prog);
    i.run_main()
}
