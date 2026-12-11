//! Shared AST + diagnostics. Owned by the integrator; syntax/types/vm/native build on this.
use std::collections::HashMap;

#[derive(Clone, Debug, Default, PartialEq)]
pub struct Span {
    pub start: usize,
    pub end: usize,
    pub line: usize,
    pub col: usize,
}
impl Span {
    pub fn new(start: usize, end: usize, line: usize, col: usize) -> Self { Self { start, end, line, col } }
    pub fn merge(&self, o: &Span) -> Span {
        Span { start: self.start.min(o.start), end: self.end.max(o.end), line: self.line, col: self.col }
    }
}

#[derive(Clone, Debug)]
pub struct Diagnostic {
    pub code: String,
    pub message: String,
    pub file: String,
    pub span: Span,
    pub fix: Option<String>,
    pub severity: String, // "error" | "warning"
}
impl Diagnostic {
    pub fn new(code: &str, message: impl Into<String>, file: &str, span: Span) -> Self {
        Self { code: code.into(), message: message.into(), file: file.into(), span, fix: None, severity: "error".into() }
    }
    pub fn with_fix(mut self, fix: impl Into<String>) -> Self { self.fix = Some(fix.into()); self }
    pub fn warning(mut self) -> Self { self.severity = "warning".into(); self }
    pub fn to_json(&self) -> String {
        format!(
            "{{\"code\":{},\"severity\":{},\"message\":{},\"file\":{},\"line\":{},\"column\":{},\"span\":{{\"start\":{},\"end\":{}}},\"fix\":{}}}",
            json_str(&self.code), json_str(&self.severity), json_str(&self.message), json_str(&self.file),
            self.span.line, self.span.col, self.span.start, self.span.end,
            self.fix.as_ref().map(|f| json_str(f)).unwrap_or_else(|| "null".into())
        )
    }
    pub fn render(&self, src: &str) -> String {
        let mut out = format!("{}:{}:{}: {} [{}]: {}\n", self.file, self.span.line, self.span.col, self.severity, self.code, self.message);
        if let Some(line) = src.lines().nth(self.span.line.saturating_sub(1)) {
            out.push_str(&format!("  {}\n  {}^\n", line, " ".repeat(self.span.col.saturating_sub(1))));
        }
        if let Some(f) = &self.fix { out.push_str(&format!("  fix: {}\n", f)); }
        out
    }
}

pub fn json_str(s: &str) -> String {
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

#[derive(Clone, Debug, PartialEq)]
pub enum TypeExpr {
    Named(String, Vec<TypeExpr>),
    Fn(Vec<TypeExpr>, Box<TypeExpr>),
    Unknown,
}
impl TypeExpr {
    pub fn named(n: &str) -> Self { TypeExpr::Named(n.into(), vec![]) }
    pub fn name(&self) -> &str {
        match self { TypeExpr::Named(n, _) => n, TypeExpr::Fn(..) => "Fn", TypeExpr::Unknown => "Unknown" }
    }
    pub fn args(&self) -> &[TypeExpr] {
        match self { TypeExpr::Named(_, a) => a, _ => &[] }
    }
    pub fn display(&self) -> String {
        match self {
            TypeExpr::Named(n, a) if a.is_empty() => n.clone(),
            TypeExpr::Named(n, a) => format!("{}<{}>", n, a.iter().map(|t| t.display()).collect::<Vec<_>>().join(", ")),
            TypeExpr::Fn(p, r) => format!("fn({}) -> {}", p.iter().map(|t| t.display()).collect::<Vec<_>>().join(", "), r.display()),
            TypeExpr::Unknown => "Unknown".into(),
        }
    }
    pub fn is_unknown(&self) -> bool { matches!(self, TypeExpr::Unknown) }
}
impl Default for TypeExpr { fn default() -> Self { TypeExpr::Unknown } }

#[derive(Clone, Debug, PartialEq)]
pub enum Pattern {
    Wildcard,
    Var(String),
    Int(i64),
    Float(f64),
    Bool(bool),
    Text(String),
    Variant { name: String, args: Vec<Pattern> },
    List(Vec<Pattern>),
}

#[derive(Clone, Debug, PartialEq)]
pub enum BinOp { Add, Sub, Mul, Div, Mod, Eq, Ne, Lt, Le, Gt, Ge, And, Or, Range }
#[derive(Clone, Debug, PartialEq)]
pub enum UnOp { Neg, Not }

#[derive(Clone, Debug, PartialEq)]
pub enum InterpPart { Lit(String), Expr(Box<Expr>) }

#[derive(Clone, Debug, PartialEq)]
pub struct Expr { pub span: Span, pub kind: ExprKind }
impl Expr {
    pub fn new(span: Span, kind: ExprKind) -> Self { Self { span, kind } }
}

#[derive(Clone, Debug, PartialEq)]
pub struct CallArg { pub name: Option<String>, pub value: Expr }

#[derive(Clone, Debug, PartialEq)]
pub enum ExprKind {
    Int(i64),
    Float(f64),
    Bool(bool),
    Text(String),
    Interpolated(Vec<InterpPart>),
    List(Vec<Expr>),
    MapLit(Vec<(Expr, Expr)>),
    Var(String),
    Block(Vec<Stmt>, Option<Box<Expr>>),
    Binary { op: BinOp, left: Box<Expr>, right: Box<Expr> },
    Unary { op: UnOp, expr: Box<Expr> },
    Call { func: Box<Expr>, args: Vec<CallArg>, type_args: Vec<TypeExpr> },
    Pipe { left: Box<Expr>, right: Box<Expr> },
    If { cond: Box<Expr>, then: Box<Expr>, else_: Option<Box<Expr>> },
    Match { scrut: Box<Expr>, arms: Vec<MatchArm> },
    Field { obj: Box<Expr>, name: String },
    Index { obj: Box<Expr>, index: Box<Expr> },
    RecordLit { ty: Option<String>, fields: Vec<(String, Expr)>, spread: Option<Box<Expr>> },
    Lambda { params: Vec<Param>, body: Box<Expr>, effects: Vec<String> },
    Try(Box<Expr>),
    For { var: String, iter: Box<Expr>, body: Box<Expr> },
    While { cond: Box<Expr>, body: Box<Expr> },
    Return(Box<Expr>),
    Spawn(Box<Expr>),
}

#[derive(Clone, Debug, PartialEq)]
pub struct MatchArm { pub pattern: Pattern, pub body: Expr, pub span: Span }

#[derive(Clone, Debug, PartialEq)]
pub struct Param { pub name: String, pub ty: TypeExpr, pub span: Span }

#[derive(Clone, Debug, PartialEq)]
pub struct Stmt { pub span: Span, pub kind: StmtKind }

#[derive(Clone, Debug, PartialEq)]
pub enum StmtKind {
    Let { name: String, mutable: bool, ty: Option<TypeExpr>, value: Expr },
    Assign { name: String, value: Expr },
    Expr(Expr),
}

#[derive(Clone, Debug, PartialEq)]
pub struct VariantField { pub name: Option<String>, pub ty: TypeExpr }
#[derive(Clone, Debug, PartialEq)]
pub struct VariantDecl { pub name: String, pub fields: Vec<VariantField>, pub span: Span }

#[derive(Clone, Debug, PartialEq)]
pub enum TypeKind {
    Record(Vec<(String, TypeExpr)>),
    Variant(Vec<VariantDecl>),
}

#[derive(Clone, Debug, PartialEq)]
pub struct TypeDecl {
    pub name: String,
    pub kind: TypeKind,
    pub span: Span,
    pub doc: Option<String>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct FnDecl {
    pub name: String,
    pub params: Vec<Param>,
    pub ret: Option<TypeExpr>,
    pub effects: Vec<String>,
    pub body: Expr,
    pub span: Span,
    pub doc: Option<String>,
    pub file: String,
}

#[derive(Clone, Debug, PartialEq, Default)]
pub struct Program {
    pub types: Vec<TypeDecl>,
    pub fns: Vec<FnDecl>,
    pub imports: Vec<String>,
    pub file: String,
}
impl Program {
    pub fn type_map(&self) -> HashMap<String, TypeDecl> {
        let mut m = HashMap::new();
        for t in &self.types { m.insert(t.name.clone(), t.clone()); }
        m
    }
    pub fn fn_map(&self) -> HashMap<String, FnDecl> {
        let mut m = HashMap::new();
        for f in &self.fns { m.insert(f.name.clone(), f.clone()); }
        m
    }
    /// variant name -> (type name, decl)
    pub fn variant_map(&self) -> HashMap<String, (String, VariantDecl)> {
        let mut m = HashMap::new();
        for t in &self.types {
            if let TypeKind::Variant(vs) = &t.kind {
                for v in vs { m.insert(v.name.clone(), (t.name.clone(), v.clone())); }
            }
        }
        m
    }
}

/// Expand `a |> f(x)` / `a |> f` into a Call Expr (span of pipe).
pub fn pipe_to_call(left: Expr, right: Expr) -> Expr {
    let span = left.span.merge(&right.span);
    match right.kind {
        ExprKind::Call { func, mut args, type_args } => {
            let mut all = vec![CallArg { name: None, value: left }];
            all.append(&mut args);
            Expr::new(span, ExprKind::Call { func, args: all, type_args })
        }
        other => {
            let callee = Expr::new(right.span.clone(), other);
            Expr::new(span, ExprKind::Call { func: Box::new(callee), args: vec![CallArg { name: None, value: left }], type_args: vec![] })
        }
    }
}
