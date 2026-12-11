//! Runtime values, primitive builtins, JSON. Owned by integrator; interp/vm/native share this.
use crate::ast::{BinOp, Expr, Param};
use std::cell::Cell;
use std::collections::BTreeMap;
use std::rc::Rc;

#[derive(Clone, Debug)]
pub struct ClosureVal {
    pub params: Vec<Param>,
    pub body: Expr,
    pub env: Vec<(String, Value)>, // captured by value (snapshot)
    pub effects: Vec<String>,
}

#[derive(Clone, Debug)]
pub enum Value {
    Int(i64),
    Float(f64),
    Bool(bool),
    Text(String),
    Bytes(Vec<u8>),
    List(Vec<Value>),
    Map(Vec<(Value, Value)>),
    Record { ty: String, fields: Vec<(String, Value)> },
    Variant { ty: String, name: String, args: Vec<Value>, fields: Vec<(String, Value)> },
    Closure(Rc<ClosureVal>),
    Builtin(String),
    UserFn(String),
}

pub type Env = Vec<(String, Value)>;

pub fn env_get(env: &Env, name: &str) -> Option<Value> {
    env.iter().rev().find(|(n, _)| n == name).map(|(_, v)| v.clone())
}
pub fn env_set(env: &mut Env, name: &str, v: Value) {
    if let Some(e) = env.iter_mut().rev().find(|(n, _)| n == name) { e.1 = v; } else { env.push((name.into(), v)); }
}
pub fn env_push_scope(env: &Env) -> Env { env.clone() }

#[derive(Clone, Debug)]
pub enum Flow {
    ErrVal(Value),   // propagation of a Result Err via `?` / return of Err
    Fail(String),    // runtime failure (message)
    Return(Value),
}
pub type R<T> = Result<T, Flow>;
pub fn fail<T>(m: impl Into<String>) -> R<T> { Err(Flow::Fail(m.into())) }
impl From<String> for Flow { fn from(s: String) -> Self { Flow::Fail(s) } }
impl From<&str> for Flow { fn from(s: &str) -> Self { Flow::Fail(s.into()) } }

impl Value {
    pub fn type_name(&self) -> String {
        match self {
            Value::Int(_) => "Int".into(), Value::Float(_) => "Float".into(), Value::Bool(_) => "Bool".into(),
            Value::Text(_) => "Text".into(), Value::Bytes(_) => "Bytes".into(),
            Value::List(_) => "List".into(), Value::Map(_) => "Map".into(),
            Value::Record { ty, .. } => ty.clone(), Value::Variant { ty, .. } => ty.clone(),
            Value::Closure(_) | Value::Builtin(_) | Value::UserFn(_) => "Fn".into(),
        }
    }
    pub fn truthy(&self) -> R<bool> {
        match self { Value::Bool(b) => Ok(*b), _ => fail(format!("expected Bool condition, got {}", self.type_name())) }
    }
    pub fn as_int(&self) -> Option<i64> { match self { Value::Int(i) => Some(*i), _ => None } }
    pub fn as_float(&self) -> Option<f64> {
        match self { Value::Int(i) => Some(*i as f64), Value::Float(f) => Some(*f), _ => None }
    }
    pub fn field(&self, name: &str) -> Option<Value> {
        match self {
            Value::Record { fields, .. } => fields.iter().find(|(n, _)| n == name).map(|(_, v)| v.clone()),
            Value::Variant { fields, args, .. } => {
                if let Some((_, v)) = fields.iter().find(|(n, _)| n == name) { return Some(v.clone()); }
                // positional payload access by index name not supported; named fields only
                let _ = args; None
            }
            _ => None,
        }
    }
    pub fn display(&self) -> String {
        match self {
            Value::Int(i) => i.to_string(),
            Value::Float(f) => fmt_float(*f),
            Value::Bool(b) => b.to_string(),
            Value::Text(s) => s.clone(),
            Value::Bytes(b) => format!("{:?}", b),
            Value::List(xs) => format!("[{}]", xs.iter().map(|v| v.debug()).collect::<Vec<_>>().join(", ")),
            Value::Map(m) => format!("{{{}}}", m.iter().map(|(k, v)| format!("{}: {}", k.debug(), v.debug())).collect::<Vec<_>>().join(", ")),
            Value::Record { ty, fields } => {
                if fields.is_empty() { return ty.clone(); }
                format!("{} {{ {} }}", ty, fields.iter().map(|(n, v)| format!("{}: {}", n, v.debug())).collect::<Vec<_>>().join(", "))
            }
            Value::Variant { name, args, fields, .. } => {
                if !fields.is_empty() {
                    // named payload: Walking(speed: 1.5)
                    let inner = fields.iter().map(|(n, v)| format!("{}: {}", n, v.debug())).collect::<Vec<_>>().join(", ");
                    format!("{}({})", name, inner)
                } else if args.is_empty() { name.clone() }
                else { format!("{}({})", name, args.iter().map(|v| v.debug()).collect::<Vec<_>>().join(", ")) }
            }
            Value::Closure(_) => "<fn>".into(),
            Value::Builtin(n) => format!("<builtin {}>", n),
            Value::UserFn(n) => format!("<fn {}>", n),
        }
    }
    pub fn debug(&self) -> String {
        match self {
            Value::Text(s) => crate::ast::json_str(s),
            Value::List(xs) => format!("[{}]", xs.iter().map(|v| v.debug()).collect::<Vec<_>>().join(", ")),
            Value::Map(m) => format!("{{{}}}", m.iter().map(|(k, v)| format!("{}: {}", k.debug(), v.debug())).collect::<Vec<_>>().join(", ")),
            other => other.display(),
        }
    }
    pub fn is_error_variant(&self) -> Option<Value> {
        if let Value::Variant { ty, name, args, .. } = self {
            if ty == "Result" && name == "Err" { return args.first().cloned(); }
        }
        None
    }
}

pub fn fmt_float(f: f64) -> String {
    if f == f.trunc() && f.abs() < 1e15 { format!("{:.1}", f) } else { format!("{}", f) }
}

pub fn make_ok(v: Value) -> Value { Value::Variant { ty: "Result".into(), name: "Ok".into(), args: vec![v], fields: vec![] } }
pub fn make_err(msg: impl Into<String>) -> Value {
    Value::Variant { ty: "Result".into(), name: "Err".into(),
        args: vec![Value::Variant { ty: "Error".into(), name: "Error".into(), args: vec![Value::Text(msg.into())], fields: vec![] }], fields: vec![] }
}
pub fn make_some(v: Value) -> Value { Value::Variant { ty: "Option".into(), name: "Some".into(), args: vec![v], fields: vec![] } }
pub fn make_none() -> Value { Value::Variant { ty: "Option".into(), name: "None".into(), args: vec![], fields: vec![] } }
pub fn error_text(v: &Value) -> String {
    if let Value::Variant { args, .. } = v { if let Some(Value::Text(s)) = args.first() { return s.clone(); } }
    v.display()
}

pub fn values_equal(a: &Value, b: &Value) -> bool {
    match (a, b) {
        (Value::Int(x), Value::Float(y)) => (*x as f64) == *y,
        (Value::Float(x), Value::Int(y)) => *x == (*y as f64),
        _ => format!("{:?}", a) == format!("{:?}", b),
    }
}

pub fn arith(op: &BinOp, a: Value, b: Value) -> R<Value> {
    use BinOp::*;
    match op {
        Add | Sub | Mul | Div | Mod => arith_num(op, a, b),
        Eq => Ok(Value::Bool(values_equal(&a, &b))),
        Ne => Ok(Value::Bool(!values_equal(&a, &b))),
        Lt | Le | Gt | Ge => {
            let ord = cmp_values(&a, &b)?;
            Ok(Value::Bool(match op { Lt => ord == std::cmp::Ordering::Less, Le => ord != std::cmp::Ordering::Greater, Gt => ord == std::cmp::Ordering::Greater, _ => ord != std::cmp::Ordering::Less }))
        }
        And => Ok(Value::Bool(a.truthy()? && b.truthy()?)),
        Or => Ok(Value::Bool(a.truthy()? || b.truthy()?)),
        Range => {
            let lo = a.as_int().ok_or_else(|| Flow::Fail("range bounds must be Int".into()))?;
            let hi = b.as_int().ok_or_else(|| Flow::Fail("range bounds must be Int".into()))?;
            Ok(Value::List((lo..hi).map(Value::Int).collect()))
        }
    }
}

fn cmp_values(a: &Value, b: &Value) -> R<std::cmp::Ordering> {
    use std::cmp::Ordering::*;
    match (a, b) {
        _ if a.as_float().is_some() && b.as_float().is_some() && (matches!(a, Value::Int(_) | Value::Float(_)) && matches!(b, Value::Int(_) | Value::Float(_))) => {
            let x = a.as_float().unwrap(); let y = b.as_float().unwrap();
            Ok(x.partial_cmp(&y).unwrap_or(Equal))
        }
        (Value::Text(x), Value::Text(y)) => Ok(x.cmp(y)),
        (Value::Bool(x), Value::Bool(y)) => Ok(x.cmp(y)),
        _ => fail(format!("cannot compare {} and {}", a.type_name(), b.type_name())),
    }
}

fn arith_num(op: &BinOp, a: Value, b: Value) -> R<Value> {
    use BinOp::*;
    // Text concat
    if *op == Add {
        if let (Value::Text(x), Value::Text(y)) = (&a, &b) { return Ok(Value::Text(format!("{}{}", x, y))); }
        if let (Value::List(x), Value::List(y)) = (&a, &b) { let mut v = x.clone(); v.extend(y.iter().cloned()); return Ok(Value::List(v)); }
    }
    match (&a, &b) {
        (Value::Int(x), Value::Int(y)) => {
            let r = match op {
                Add => x.checked_add(*y), Sub => x.checked_sub(*y), Mul => x.checked_mul(*y),
                Div => { if *y == 0 { return fail("division by zero"); } x.checked_div(*y) }
                Mod => { if *y == 0 { return fail("division by zero (mod)"); } x.checked_rem(*y) }
                _ => unreachable!(),
            };
            match r { Some(v) => Ok(Value::Int(v)), None => fail("integer overflow") }
        }
        _ => {
            let x = a.as_float().ok_or_else(|| Flow::Fail(format!("arithmetic on non-number {} {}", a.type_name(), op_str(op))))?;
            let y = b.as_float().ok_or_else(|| Flow::Fail(format!("arithmetic on non-number {}", b.type_name())))?;
            Ok(Value::Float(match op { Add => x + y, Sub => x - y, Mul => x * y, Div => x / y, Mod => x % y, _ => unreachable!() }))
        }
    }
}
pub fn op_str(op: &BinOp) -> &'static str {
    use BinOp::*;
    match op { Add => "+", Sub => "-", Mul => "*", Div => "/", Mod => "%", Eq => "==", Ne => "!=", Lt => "<", Le => "<=", Gt => ">", Ge => ">=", And => "&&", Or => "||", Range => ".." }
}

// ---------- deterministic rand (splitmix64, seeded per process) ----------
thread_local! { static RNG: Cell<u64> = Cell::new(0x853c49e6748fea9b); }
pub fn rand_next_u64() -> u64 {
    RNG.with(|c| {
        let mut z = c.get().wrapping_add(0x9e3779b97f4a7c15);
        c.set(z);
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
        z ^ (z >> 31)
    })
}
pub fn rand_seed(s: u64) { RNG.with(|c| c.set(s ^ 0x853c49e6748fea9b)); }

thread_local! { static CLOCK_OFFSET: Cell<i64> = Cell::new(0); }

/// Primitive builtins NOT requiring callbacks. Names include "fs.read_text" etc.
pub fn call_primitive(name: &str, args: Vec<Value>) -> R<Value> {
    match name {
        "print" | "print_line" => {
            let s = args.first().map(|v| v.display()).unwrap_or_default();
            println!("{}", s);
            Ok(Value::Variant { ty: "Unit".into(), name: "Unit".into(), args: vec![], fields: vec![] })
        }
        "len" => {
            let v = &args[0];
            Ok(Value::Int(match v {
                Value::Text(s) => s.chars().count() as i64,
                Value::List(x) => x.len() as i64,
                Value::Map(m) => m.len() as i64,
                Value::Bytes(b) => b.len() as i64,
                _ => return fail(format!("len of {}", v.type_name())),
            }))
        }
        "push" => { let mut v = args.clone(); let item = v.pop().unwrap(); let list = v.pop().unwrap();
            match list { Value::List(mut xs) => { xs.push(item); Ok(Value::List(xs)) } _ => fail("push expects List") } }
        "set_at" => {
            let idx = args[1].as_int().ok_or_else(|| Flow::Fail("set_at index must be Int".into()))?;
            match &args[0] {
                Value::List(xs) => {
                    if idx < 0 || idx as usize >= xs.len() {
                        return fail(format!("index out of bounds: {} (list length {}) — fix: check the index against len()", idx, xs.len()));
                    }
                    let mut xs = xs.clone(); xs[idx as usize] = args[2].clone(); Ok(Value::List(xs))
                }
                _ => fail("set_at expects List"),
            }
        }
        "concat" => {
            match (&args[0], &args[1]) {
                (Value::List(a), Value::List(b)) => { let mut v = a.clone(); v.extend(b.iter().cloned()); Ok(Value::List(v)) }
                (Value::Text(a), Value::Text(b)) => Ok(Value::Text(format!("{}{}", a, b))),
                _ => fail("concat expects two Lists or two Texts"),
            }
        }
        "range" => {
            let (lo, hi) = if args.len() == 1 { (0, args[0].as_int().unwrap_or(0)) } else { (args[0].as_int().unwrap_or(0), args[1].as_int().unwrap_or(0)) };
            Ok(Value::List((lo..hi).map(Value::Int).collect()))
        }
        "sum" => {
            let xs = match &args[0] { Value::List(x) => x, _ => return fail("sum expects List") };
            if xs.iter().any(|v| matches!(v, Value::Float(_))) {
                Ok(Value::Float(xs.iter().map(|v| v.as_float().unwrap_or(0.0)).sum()))
            } else {
                let mut t: i64 = 0;
                for v in xs { t = t.checked_add(v.as_int().unwrap_or(0)).ok_or_else(|| Flow::Fail("integer overflow in sum".into()))?; }
                Ok(Value::Int(t))
            }
        }
        "min" | "max" => {
            let is_min = name == "min";
            if args.len() == 2 && args[0].as_float().is_some() && args[1].as_float().is_some() && matches!(args[0], Value::Int(_) | Value::Float(_)) {
                let (x, y) = (args[0].as_float().unwrap(), args[1].as_float().unwrap());
                let both_float = matches!(args[0], Value::Float(_)) || matches!(args[1], Value::Float(_));
                let r = if is_min { x.min(y) } else { x.max(y) };
                return Ok(if both_float { Value::Float(r) } else { Value::Int(r as i64) });
            }
            let xs = match &args[0] { Value::List(x) => x, _ => return fail("min/max expects List or two numbers") };
            if xs.is_empty() { return Ok(make_none()); }
            let mut best = xs[0].clone();
            for v in &xs[1..] {
                let c = cmp_values(v, &best)?;
                if (is_min && c == std::cmp::Ordering::Less) || (!is_min && c == std::cmp::Ordering::Greater) { best = v.clone(); }
            }
            Ok(best)
        }
        "abs" => Ok(match &args[0] { Value::Int(i) => Value::Int(i.abs()), Value::Float(f) => Value::Float(f.abs()), _ => return fail("abs") }),
        "sqrt" => Ok(Value::Float(args[0].as_float().unwrap_or(0.0).sqrt())),
        "sin" => Ok(Value::Float(args[0].as_float().unwrap_or(0.0).sin())),
        "cos" => Ok(Value::Float(args[0].as_float().unwrap_or(0.0).cos())),
        "floor" => Ok(Value::Int(args[0].as_float().unwrap_or(0.0).floor() as i64)),
        "ceil" => Ok(Value::Int(args[0].as_float().unwrap_or(0.0).ceil() as i64)),
        "round" => Ok(Value::Int(args[0].as_float().unwrap_or(0.0).round() as i64)),
        "to_text" => Ok(Value::Text(args[0].display())),
        "to_int" => Ok(match &args[0] { Value::Int(i) => Value::Int(*i), Value::Float(f) => Value::Int(*f as i64), Value::Text(s) => match s.trim().parse::<i64>() { Ok(i) => Value::Int(i), Err(_) => return Ok(make_err("cannot parse Int")) }, _ => return fail("to_int") }),
        "to_float" => Ok(match &args[0] { Value::Float(f) => Value::Float(*f), Value::Int(i) => Value::Float(*i as f64), Value::Text(s) => match s.trim().parse::<f64>() { Ok(f) => Value::Float(f), Err(_) => return Ok(make_err("cannot parse Float")) }, _ => return fail("to_float") }),
        "parse_int" => match args[0].display().trim().parse::<i64>() { Ok(i) => Ok(make_ok(Value::Int(i))), Err(_) => Ok(make_err(format!("cannot parse Int from {:?}", args[0].display()))) },
        "parse_float" => match args[0].display().trim().parse::<f64>() { Ok(f) => Ok(make_ok(Value::Float(f))), Err(_) => Ok(make_err("cannot parse Float")) },
        "first" => match &args[0] { Value::List(xs) => Ok(xs.first().cloned().map(make_some).unwrap_or_else(make_none)), _ => fail("first") },
        "last" => match &args[0] { Value::List(xs) => Ok(xs.last().cloned().map(make_some).unwrap_or_else(make_none)), _ => fail("last") },
        "is_empty" => Ok(Value::Bool(match &args[0] { Value::List(x) => x.is_empty(), Value::Text(s) => s.is_empty(), Value::Map(m) => m.is_empty(), _ => return fail("is_empty") })),
        "contains" => match (&args[0], &args[1]) {
            (Value::Text(s), Value::Text(sub)) => Ok(Value::Bool(s.contains(sub.as_str()))),
            (Value::List(xs), v) => Ok(Value::Bool(xs.iter().any(|x| values_equal(x, v)))),
            _ => fail("contains"),
        },
        "split" => match (&args[0], &args[1]) {
            (Value::Text(s), Value::Text(sep)) => Ok(Value::List(if sep.is_empty() { vec![Value::Text(s.clone())] } else { s.split(sep.as_str()).map(|p| Value::Text(p.into())).collect() })),
            _ => fail("split"),
        },
        "join" => match (&args[0], &args[1]) {
            (Value::List(xs), Value::Text(sep)) => Ok(Value::Text(xs.iter().map(|v| v.display()).collect::<Vec<_>>().join(sep))),
            _ => fail("join"),
        },
        "trim" => Ok(Value::Text(args[0].display().trim().into())),
        "upper" => Ok(Value::Text(args[0].display().to_uppercase())),
        "lower" => Ok(Value::Text(args[0].display().to_lowercase())),
        "starts_with" => Ok(Value::Bool(args[0].display().starts_with(&args[1].display()))),
        "ends_with" => Ok(Value::Bool(args[0].display().ends_with(&args[1].display()))),
        "reverse" => match &args[0] {
            Value::List(xs) => Ok(Value::List(xs.iter().rev().cloned().collect())),
            Value::Text(s) => Ok(Value::Text(s.chars().rev().collect())),
            _ => fail("reverse"),
        },
        "keys" => match &args[0] { Value::Map(m) => Ok(Value::List(m.iter().map(|(k, _)| k.clone()).collect())), _ => fail("keys") },
        "values" => match &args[0] { Value::Map(m) => Ok(Value::List(m.iter().map(|(_, v)| v.clone()).collect())), _ => fail("values") },
        "get" => match &args[0] {
            Value::Map(m) => Ok(m.iter().find(|(k, _)| values_equal(k, &args[1])).map(|(_, v)| make_some(v.clone())).unwrap_or_else(make_none)),
            Value::List(xs) => { let i = args[1].as_int().unwrap_or(-1); Ok(xs.get(i as usize).cloned().map(make_some).unwrap_or_else(make_none)) }
            Value::Text(_) => fail("get on Text: use index"),
            _ => fail("get"),
        },
        "insert" => match &args[0] {
            Value::Map(m) => { let mut m = m.clone(); if let Some(e) = m.iter_mut().find(|(k, _)| values_equal(k, &args[1])) { e.1 = args[2].clone(); } else { m.push((args[1].clone(), args[2].clone())); } Ok(Value::Map(m)) }
            _ => fail("insert expects Map"),
        },
        "text_of_bytes" => match &args[0] { Value::Bytes(b) => Ok(make_ok(Value::Text(String::from_utf8_lossy(b).into_owned()))), _ => fail("text_of_bytes") },
        "bytes_of_text" => match &args[0] { Value::Text(s) => Ok(Value::Bytes(s.as_bytes().to_vec())), _ => fail("bytes_of_text") },
        "json_encode" => Ok(Value::Text(json_encode(&args[0]))),
        "json.encode" => Ok(Value::Text(json_encode(&args[0]))),
        "json_decode" | "json.decode" => Ok(json_decode(&args[0].display())),
        "fs.read_text" => {
            let p = args[0].display();
            match std::fs::read_to_string(&p) { Ok(s) => Ok(make_ok(Value::Text(s))), Err(e) => Ok(make_err(format!("cannot read {}: {}", p, e))) }
        }
        "fs.write_text" => {
            let p = args[0].display(); let content = args[1].display();
            match std::fs::write(&p, &content) { Ok(()) => Ok(make_ok(Value::Variant { ty: "Unit".into(), name: "Unit".into(), args: vec![], fields: vec![] })), Err(e) => Ok(make_err(format!("cannot write {}: {}", p, e))) }
        }
        "fs.exists" => Ok(Value::Bool(std::path::Path::new(&args[0].display()).exists())),
        "time.now" | "now" => {
            let dur = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap_or_default();
            CLOCK_OFFSET.with(|c| Ok(Value::Int(dur.as_millis() as i64 + c.get())))
        }
        "rand.int" | "rand_int" => {
            let bound = args[0].as_int().unwrap_or(0);
            if bound <= 0 { return fail("rand_int bound must be positive"); }
            Ok(Value::Int((rand_next_u64() % bound as u64) as i64))
        }
        "rand.float" | "rand_float" => Ok(Value::Float((rand_next_u64() >> 11) as f64 / (1u64 << 53) as f64)),
        "rand.seed" => { rand_seed(args[0].as_int().unwrap_or(0) as u64); Ok(Value::Variant { ty: "Unit".into(), name: "Unit".into(), args: vec![], fields: vec![] }) }
        "net.get" => Ok(make_err("net.get is not available in this build (no network stack linked); use fs or pure code")),
        // GUI builtins: real implementations exist only in the native backend
        // (Win32). Interpreted/VM runs get inert stubs so programs degrade
        // gracefully (gui_open=false, gui_begin=false ends loops immediately).
        "gui_open" => Ok(Value::Bool(false)),
        "gui_close" => Ok(Value::Bool(false)),
        "gui_should_close" => Ok(Value::Bool(true)),
        "gui_begin" => Ok(Value::Bool(false)),
        "gui_end" => Ok(Value::Variant { ty: "Unit".into(), name: "Unit".into(), args: vec![], fields: vec![] }),
        "gui_rect" | "gui_circle" | "gui_text" | "gui_delay" | "gui_tri" | "gui_line" => Ok(Value::Variant { ty: "Unit".into(), name: "Unit".into(), args: vec![], fields: vec![] }),
        "gui_key" => Ok(Value::Bool(false)),
        "gui_mouse" => Ok(Value::List(vec![Value::Int(0), Value::Int(0), Value::Int(0)])),
        "read_line" => {
            use std::io::BufRead;
            let mut line = String::new();
            let stdin = std::io::stdin();
            let mut lock = stdin.lock();
            match lock.read_line(&mut line) {
                Ok(_) => Ok(Value::Text(line.trim_end_matches(['\n', '\r']).to_string())),
                Err(e) => Ok(make_err(format!("cannot read line: {}", e))),
            }
        }
        "exit" => fail(format!("exit({})", args[0].display())),
        _ => fail(format!("unknown builtin '{}'", name)),
    }
}

pub fn is_primitive_builtin(name: &str) -> bool {
    matches!(name,
        "print"|"print_line"|"len"|"push"|"set_at"|"concat"|"range"|"sum"|"min"|"max"|"abs"|"sqrt"|"sin"|"cos"|"floor"|"ceil"|"round"|
        "to_text"|"to_int"|"to_float"|"parse_int"|"parse_float"|"first"|"last"|"is_empty"|"contains"|"split"|"join"|
        "trim"|"upper"|"lower"|"starts_with"|"ends_with"|"reverse"|"keys"|"values"|"get"|"insert"|"text_of_bytes"|
        "bytes_of_text"|"json_encode"|"json.encode"|"json_decode"|"json.decode"|"fs.read_text"|"fs.write_text"|"fs.exists"|
        "time.now"|"now"|"rand.int"|"rand_int"|"rand.float"|"rand_float"|"rand.seed"|"net.get"|"read_line"|"exit"|
        "gui_open"|"gui_close"|"gui_should_close"|"gui_begin"|"gui_end"|"gui_rect"|"gui_circle"|"gui_text"|"gui_key"|"gui_mouse"|"gui_delay"|"gui_tri"|"gui_line")
}
pub fn is_callback_builtin(name: &str) -> bool { matches!(name, "map"|"filter"|"fold"|"reduce"|"any"|"all"|"find"|"sort_by"|"zip_with") }
pub fn builtin_effects(name: &str) -> Vec<&'static str> {
    if name.starts_with("fs.") || name == "print" || name == "print_line" || name == "read_line" || name.starts_with("gui_") { vec!["io"] }
    else if name.starts_with("time.") || name == "now" { vec!["time"] }
    else if name.starts_with("rand") { vec!["rand"] }
    else if name.starts_with("net.") { vec!["net"] }
    else if name == "spawn" { vec!["spawn"] }
    else { vec![] }
}

/// All builtin names resolvable as values (for checker/interp).
pub const BUILTIN_NAMES: &[&str] = &[
    "print","print_line","len","push","set_at","concat","range","sum","min","max","abs","sqrt","sin","cos","floor","ceil","round",
    "to_text","to_int","to_float","parse_int","parse_float","first","last","is_empty","contains","split","join",
    "trim","upper","lower","starts_with","ends_with","reverse","keys","values","get","insert","text_of_bytes",
    "bytes_of_text","json_encode","json.decode","json_decode","fs.read_text","fs.write_text","fs.exists",
    "time.now","now","rand.int","rand_int","rand.float","rand_float","rand.seed","net.get","read_line",
    "gui_open","gui_close","gui_should_close","gui_begin","gui_end","gui_rect","gui_circle","gui_text","gui_key","gui_mouse","gui_delay","gui_tri","gui_line",
    "map","filter","fold","reduce","any","all","find","sort_by","spawn",
];

pub fn json_encode(v: &Value) -> String {
    match v {
        Value::Int(i) => i.to_string(), Value::Float(f) => fmt_float(*f), Value::Bool(b) => b.to_string(),
        Value::Text(s) => crate::ast::json_str(s),
        Value::Bytes(b) => crate::ast::json_str(&String::from_utf8_lossy(b)),
        Value::List(xs) => format!("[{}]", xs.iter().map(json_encode).collect::<Vec<_>>().join(",")),
        Value::Map(m) => {
            let mut parts = vec![];
            for (k, val) in m { parts.push(format!("{}:{}", crate::ast::json_str(&k.display()), json_encode(val))); }
            format!("{{{}}}", parts.join(","))
        }
        Value::Record { fields, .. } => format!("{{{}}}", fields.iter().map(|(n, val)| format!("{}:{}", crate::ast::json_str(n), json_encode(val))).collect::<Vec<_>>().join(",")),
        Value::Variant { name, args, ty, .. } if ty == "Option" => match args.first() { Some(a) => json_encode(a), None => "null".into() },
        Value::Variant { name, args, fields, .. } => {
            if !fields.is_empty() { format!("{{{}}}", fields.iter().map(|(n, val)| format!("{}:{}", crate::ast::json_str(n), json_encode(val))).collect::<Vec<_>>().join(",")) }
            else if args.len() == 1 { json_encode(&args[0]) }
            else if args.is_empty() { crate::ast::json_str(name) }
            else { format!("[{}]", args.iter().map(json_encode).collect::<Vec<_>>().join(",")) }
        }
        other => crate::ast::json_str(&other.display()),
    }
}

pub fn json_decode(s: &str) -> Value {
    let mut p = JsonParser { chars: s.chars().collect(), i: 0 };
    match p.value() {
        Ok(v) => make_ok(v),
        Err(e) => make_err(format!("invalid JSON: {}", e)),
    }
}
struct JsonParser { chars: Vec<char>, i: usize }
impl JsonParser {
    fn ws(&mut self) { while self.i < self.chars.len() && self.chars[self.i].is_whitespace() { self.i += 1; } }
    fn peek(&self) -> Option<char> { self.chars.get(self.i).copied() }
    fn value(&mut self) -> Result<Value, String> {
        self.ws();
        match self.peek().ok_or("unexpected end")? {
            '{' => { self.i += 1; let mut m = BTreeMap::new(); let mut pairs = vec![];
                self.ws(); if self.peek() == Some('}') { self.i += 1; return Ok(Value::Map(pairs)); }
                loop { self.ws(); let k = match self.value()? { Value::Text(s) => s, _ => return Err("object key must be string".into()) };
                    self.ws(); if self.peek() != Some(':') { return Err("expected ':'".into()); } self.i += 1;
                    let v = self.value()?; pairs.push((Value::Text(k.clone()), v)); m.insert(k, Value::Int(0));
                    self.ws(); match self.peek() { Some(',') => { self.i += 1; } Some('}') => { self.i += 1; break; } _ => return Err("expected ',' or '}'".into()) } }
                Ok(Value::Map(pairs)) }
            '[' => { self.i += 1; let mut xs = vec![]; self.ws();
                if self.peek() == Some(']') { self.i += 1; return Ok(Value::List(xs)); }
                loop { xs.push(self.value()?); self.ws(); match self.peek() { Some(',') => { self.i += 1; } Some(']') => { self.i += 1; break; } _ => return Err("expected ',' or ']'".into()) } }
                Ok(Value::List(xs)) }
            '"' => Ok(Value::Text(self.string()?)),
            't' => { self.lit("true")?; Ok(Value::Bool(true)) }
            'f' => { self.lit("false")?; Ok(Value::Bool(false)) }
            'n' => { self.lit("null")?; Ok(make_none()) }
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
                '\\' => { let e = self.peek().ok_or("bad escape")?; self.i += 1;
                    match e { '"' => o.push('"'), '\\' => o.push('\\'), '/' => o.push('/'), 'n' => o.push('\n'), 't' => o.push('\t'), 'r' => o.push('\r'),
                        'u' => { let hex: String = (0..4).filter_map(|_| { let c = self.peek()?; self.i += 1; Some(c) }).collect();
                            let n = u32::from_str_radix(&hex, 16).map_err(|_| "bad \\u")?; o.push(char::from_u32(n).unwrap_or('?')); }
                        _ => return Err("bad escape".into()) } }
                _ => o.push(c),
            }
        }
        Err("unterminated string".into())
    }
    fn number(&mut self) -> Result<Value, String> {
        let start = self.i;
        while self.i < self.chars.len() && (self.chars[self.i].is_ascii_digit() || matches!(self.chars[self.i], '-' | '+' | '.' | 'e' | 'E')) { self.i += 1; }
        let s: String = self.chars[start..self.i].iter().collect();
        if let Ok(i) = s.parse::<i64>() { return Ok(Value::Int(i)); }
        s.parse::<f64>().map(Value::Float).map_err(|_| format!("bad number '{}'", s))
    }
}
