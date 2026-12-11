//! Stack bytecode VM with semantics identical to interp.rs.
//! Calls to user fns and closures execute chunks recursively through this VM.
//! Shared semantic helpers (pattern matching, variant construction, callback
//! builtins, JSON conversion, field/index access) live in interp.rs.
use crate::ast::*;
use crate::interp::{
    assign_to_env, bind_params, builtin_variant_ty, callback_builtin, check_primitive_arity,
    construct_variant, expr_contains_block, field_access, for_items, index_access, inplace_assign,
    inplace_pattern_shape, is_builtin_name, json_convert, namespaced_builtin,
    nullary_builtin_variant, nullary_variant, pattern_match, pattern_var_names, spread_fields,
    try_unwrap, unary_op, unit_value, VEnv,
};
use crate::value::*;
use std::collections::HashMap;
use std::sync::atomic::{AtomicI64, Ordering as AtomicOrdering};
use std::sync::Mutex;
use std::rc::Rc;

#[derive(Clone, Debug)]
pub struct ClosureTemplate {
    pub params: Vec<Param>,
    pub body: Expr,
    pub effects: Vec<String>,
}

#[derive(Clone, Debug)]
pub enum Instr {
    Const(Value),
    LoadVar(String),
    DefineVar(String, bool),
    AssignVar(String),
    /// In-place set_at/push/insert on an env slot; args (after the source
    /// var) are on the stack. Semantics shared with interp via
    /// `interp::inplace_assign`.
    InPlaceAssign { name: String, op: String, argc: usize },
    /// Index an env binding by reference (no whole-collection clone).
    IndexVar(String),
    Pop,
    Dup,
    EnterScope,
    ExitScope,
    Jump(usize),
    JumpIfFalse(usize),
    JumpIfTrue(usize),
    Call { argc: usize, named: Vec<Option<String>>, type_args: Vec<TypeExpr> },
    CallBuiltin { name: String, argc: usize, named: Vec<Option<String>>, type_args: Vec<TypeExpr> },
    CallVariant { ty: String, name: String, argc: usize, named: Vec<Option<String>> },
    MakeClosure(ClosureTemplate),
    MakeList(usize),
    MakeMap(usize),
    MakeRecord { ty: String, names: Vec<String> },
    RecordFromSpread { ty: String },
    RecordSet(String),
    Index,
    Field(String),
    Binary(BinOp),
    Unary(UnOp),
    ToText,
    MatchPattern { pattern: Pattern, fail_jump: usize },
    SwapPop,
    TryPropagate,
    ReturnValue,
    Fail(String),
    Unit,
    ForInit { iter_var: String, idx_var: String },
    ForNext { var: String, iter_var: String, idx_var: String, exit_jump: usize },
    NextSpawnId,
    SpawnCall,
}

#[derive(Clone, Debug)]
#[allow(dead_code)] // `params` kept for introspection/debuggers.
pub struct Chunk {
    pub instrs: Vec<Instr>,
    pub params: Vec<Param>,
}

#[derive(Clone, Debug)]
#[allow(dead_code)] // `code`/`consts` kept for API compatibility with the original stub.
pub struct BytecodeProgram {
    pub code: Vec<u8>,
    pub consts: Vec<Value>,
    pub prog: Program,
    pub chunks: HashMap<String, Chunk>,
}

pub fn compile(prog: &Program) -> Result<BytecodeProgram, String> {
    let mut chunks: HashMap<String, Chunk> = HashMap::new();
    for f in &prog.fns {
        let mut c = Compiler::new(prog, f.params.iter().map(|p| p.name.clone()).collect());
        c.compile_expr(&f.body);
        chunks.insert(f.name.clone(), Chunk { instrs: c.instrs, params: f.params.clone() });
    }
    Ok(BytecodeProgram { code: vec![], consts: vec![], prog: prog.clone(), chunks })
}

pub fn run(bp: &BytecodeProgram) -> Result<Value, String> {
    let vm = Vm::new(bp.prog.clone(), bp.chunks.clone());
    // Execute on a large-stack thread: VM calls recurse in Rust and the main
    // thread's default stack is too small for deep recursion in debug builds.
    // SAFETY: `Vm` contains Rc-based chunks and is not Send, so it cannot move.
    // The worker only borrows it through a raw pointer while this thread blocks
    // in scope + join; `vm` outlives the worker and is not accessed meanwhile.
    struct VmPtr(*const Vm);
    unsafe impl Send for VmPtr {}
    unsafe impl Sync for VmPtr {}
    let ptr = VmPtr(&vm as *const Vm);
    // Result travels back through a slot: `Value` holds Rc and is !Send, but
    // the slot is only written by the worker and only read here after joining.
    struct SlotPtr(*mut Option<Result<Value, String>>);
    unsafe impl Send for SlotPtr {}
    unsafe impl Sync for SlotPtr {}
    let mut slot: Option<Result<Value, String>> = None;
    let slot_ptr = SlotPtr(&mut slot as *mut Option<Result<Value, String>>);
    std::thread::scope(|s| {
        let handle = std::thread::Builder::new()
            .stack_size(512 << 20)
            .spawn_scoped(s, || {
                let pp = &ptr;
                let sp = &slot_ptr;
                let r = unsafe { (*pp.0).run_main() };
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

pub fn compile_and_run(prog: &Program) -> Result<Value, String> {
    let bp = compile(prog)?;
    run(&bp)
}

// ---------- Compiler ----------

struct Compiler<'a> {
    prog: &'a Program,
    variants: HashMap<String, (String, VariantDecl)>,
    instrs: Vec<Instr>,
    scopes: Vec<Vec<String>>,
    for_counter: usize,
}

impl<'a> Compiler<'a> {
    fn new(prog: &'a Program, initial_scope: Vec<String>) -> Self {
        Self {
            prog,
            variants: prog.variant_map(),
            instrs: vec![],
            scopes: vec![initial_scope],
            for_counter: 0,
        }
    }

    fn emit(&mut self, i: Instr) -> usize {
        self.instrs.push(i);
        self.instrs.len() - 1
    }

    fn patch_jump(&mut self, idx: usize, target: usize) {
        match &mut self.instrs[idx] {
            Instr::Jump(t) | Instr::JumpIfFalse(t) | Instr::JumpIfTrue(t) => *t = target,
            _ => panic!("patch_jump on non-jump"),
        }
    }

    fn patch_match_fail(&mut self, idx: usize, target: usize) {
        match &mut self.instrs[idx] {
            Instr::MatchPattern { fail_jump, .. } => *fail_jump = target,
            _ => panic!("patch_match_fail on non-match"),
        }
    }

    fn patch_for_exit(&mut self, idx: usize, target: usize) {
        match &mut self.instrs[idx] {
            Instr::ForNext { exit_jump, .. } => *exit_jump = target,
            _ => panic!("patch_for_exit on non-fornext"),
        }
    }

    fn push_scope(&mut self) { self.scopes.push(vec![]); }
    fn pop_scope(&mut self) { self.scopes.pop(); }
    fn define(&mut self, name: &str) {
        if let Some(s) = self.scopes.last_mut() { s.push(name.to_string()); }
    }
    fn is_bound(&self, name: &str) -> bool {
        self.scopes.iter().any(|s| s.iter().any(|n| n == name))
    }
    fn is_fn_name(&self, name: &str) -> bool {
        self.prog.fns.iter().any(|f| f.name == name)
    }

    fn compile_args(&mut self, args: &[CallArg]) -> Vec<Option<String>> {
        let mut named = vec![];
        for a in args {
            self.compile_expr(&a.value);
            named.push(a.name.clone());
        }
        named
    }

    fn compile_call(&mut self, func: &Expr, args: &[CallArg], type_args: &[TypeExpr]) {
        // Namespaced builtin callee.
        if let ExprKind::Field { obj, name } = &func.kind {
            if let ExprKind::Var(ns) = &obj.kind {
                if !self.is_bound(ns) {
                    if let Some(full) = namespaced_builtin(ns, name) {
                        let named = self.compile_args(args);
                        self.emit(Instr::CallBuiltin {
                            name: full,
                            argc: args.len(),
                            named,
                            type_args: type_args.to_vec(),
                        });
                        return;
                    }
                }
            }
        }
        // User variant constructor callee (not shadowed, not a top-level fn).
        if let ExprKind::Var(name) = &func.kind {
            if !self.is_bound(name) && !self.is_fn_name(name) {
                if let Some((ty, _)) = self.variants.get(name).cloned() {
                    let named = self.compile_args(args);
                    self.emit(Instr::CallVariant {
                        ty,
                        name: name.clone(),
                        argc: args.len(),
                        named,
                    });
                    return;
                }
            }
        }
        self.compile_expr(func);
        let named = self.compile_args(args);
        self.emit(Instr::Call { argc: args.len(), named, type_args: type_args.to_vec() });
    }

    fn compile_block(&mut self, stmts: &[Stmt], tail: &Option<Box<Expr>>) {
        self.emit(Instr::EnterScope);
        self.push_scope();
        for s in stmts {
            match &s.kind {
                StmtKind::Let { name, mutable, value, .. } => {
                    self.compile_expr(value);
                    self.emit(Instr::DefineVar(name.clone(), *mutable));
                    self.define(name);
                }
                StmtKind::Assign { name, value } => {
                    // In-place fast path for `x = set_at/push/insert(x, ...)`
                    // (incl. pipe form): compile only the args after the
                    // source var (evaluated left-to-right, exactly as the
                    // generic path), then mutate the slot in place at
                    // runtime. Requires the target lexically bound and the
                    // builtin unshadowed; otherwise generic compilation.
                    let fast = inplace_pattern_shape(name, value).filter(|(op, _)| {
                        self.is_bound(name)
                            && !self.is_bound(op)
                            && !self.is_fn_name(op)
                            && !self.variants.contains_key(*op)
                    });
                    match fast {
                        Some((op, rest)) => {
                            let argc = rest.len();
                            for a in rest { self.compile_expr(a); }
                            self.emit(Instr::InPlaceAssign { name: name.clone(), op: op.to_string(), argc });
                        }
                        None => {
                            self.compile_expr(value);
                            self.emit(Instr::AssignVar(name.clone()));
                        }
                    }
                }
                StmtKind::Expr(e) => {
                    self.compile_expr(e);
                    self.emit(Instr::Pop);
                }
            }
        }
        match tail {
            Some(e) => self.compile_expr(e),
            None => { self.emit(Instr::Unit); }
        }
        self.pop_scope();
        self.emit(Instr::ExitScope);
    }

    fn compile_expr(&mut self, e: &Expr) {
        match &e.kind {
            ExprKind::Int(i) => { self.emit(Instr::Const(Value::Int(*i))); }
            ExprKind::Float(f) => { self.emit(Instr::Const(Value::Float(*f))); }
            ExprKind::Bool(b) => { self.emit(Instr::Const(Value::Bool(*b))); }
            ExprKind::Text(s) => { self.emit(Instr::Const(Value::Text(s.clone()))); }
            ExprKind::Interpolated(parts) => {
                if parts.is_empty() {
                    self.emit(Instr::Const(Value::Text(String::new())));
                } else {
                    let mut first = true;
                    for p in parts {
                        match p {
                            InterpPart::Lit(s) => { self.emit(Instr::Const(Value::Text(s.clone()))); }
                            InterpPart::Expr(ex) => {
                                self.compile_expr(ex);
                                self.emit(Instr::ToText);
                            }
                        }
                        if !first { self.emit(Instr::Binary(BinOp::Add)); }
                        first = false;
                    }
                }
            }
            ExprKind::List(xs) => {
                for x in xs { self.compile_expr(x); }
                self.emit(Instr::MakeList(xs.len()));
            }
            ExprKind::MapLit(pairs) => {
                for (k, v) in pairs {
                    self.compile_expr(k);
                    self.compile_expr(v);
                }
                self.emit(Instr::MakeMap(pairs.len()));
            }
            ExprKind::Var(name) => { self.emit(Instr::LoadVar(name.clone())); }
            ExprKind::Block(stmts, tail) => self.compile_block(stmts, tail),
            ExprKind::Binary { op, left, right } => match op {
                BinOp::And => {
                    self.compile_expr(left);
                    self.emit(Instr::Dup);
                    let jf = self.emit(Instr::JumpIfFalse(usize::MAX));
                    self.emit(Instr::Pop);
                    self.compile_expr(right);
                    let je = self.emit(Instr::Jump(usize::MAX));
                    let false_label = self.instrs.len();
                    self.patch_jump(jf, false_label);
                    let end_label = self.instrs.len();
                    self.patch_jump(je, end_label);
                }
                BinOp::Or => {
                    self.compile_expr(left);
                    self.emit(Instr::Dup);
                    let jt = self.emit(Instr::JumpIfTrue(usize::MAX));
                    self.emit(Instr::Pop);
                    self.compile_expr(right);
                    let je = self.emit(Instr::Jump(usize::MAX));
                    let true_label = self.instrs.len();
                    self.patch_jump(jt, true_label);
                    let end_label = self.instrs.len();
                    self.patch_jump(je, end_label);
                }
                _ => {
                    self.compile_expr(left);
                    self.compile_expr(right);
                    self.emit(Instr::Binary(op.clone()));
                }
            },
            ExprKind::Unary { op, expr } => {
                self.compile_expr(expr);
                self.emit(Instr::Unary(op.clone()));
            }
            ExprKind::Call { func, args, type_args } => self.compile_call(func, args, type_args),
            ExprKind::Pipe { left, right } => {
                let call = pipe_to_call((**left).clone(), (**right).clone());
                self.compile_expr(&call);
            }
            ExprKind::If { cond, then, else_ } => {
                self.compile_expr(cond);
                let jf = self.emit(Instr::JumpIfFalse(usize::MAX));
                self.compile_expr(then);
                let je = self.emit(Instr::Jump(usize::MAX));
                let else_label = self.instrs.len();
                self.patch_jump(jf, else_label);
                match else_ {
                    Some(el) => self.compile_expr(el),
                    None => { self.emit(Instr::Unit); }
                }
                let end_label = self.instrs.len();
                self.patch_jump(je, end_label);
            }
            ExprKind::Match { scrut, arms } => {
                self.compile_expr(scrut);
                let mut end_jumps = vec![];
                for arm in arms {
                    self.emit(Instr::EnterScope);
                    self.push_scope();
                    for vn in pattern_var_names(&arm.pattern) { self.define(&vn); }
                    self.emit(Instr::Dup);
                    let mp = self.emit(Instr::MatchPattern { pattern: arm.pattern.clone(), fail_jump: usize::MAX });
                    self.compile_expr(&arm.body);
                    self.emit(Instr::SwapPop);
                    self.emit(Instr::ExitScope);
                    self.pop_scope();
                    let j = self.emit(Instr::Jump(usize::MAX));
                    end_jumps.push(j);
                    let next_label = self.instrs.len();
                    self.patch_match_fail(mp, next_label);
                }
                self.emit(Instr::Fail("non-exhaustive match at runtime — fix: add a wildcard arm `_`".into()));
                let end_label = self.instrs.len();
                for j in end_jumps { self.patch_jump(j, end_label); }
            }
            ExprKind::Field { obj, name } => {
                let mut handled = false;
                if let ExprKind::Var(ns) = &obj.kind {
                    if !self.is_bound(ns) {
                        if let Some(full) = namespaced_builtin(ns, name) {
                            self.emit(Instr::Const(Value::Builtin(full)));
                            handled = true;
                        }
                    }
                }
                if !handled {
                    self.compile_expr(obj);
                    self.emit(Instr::Field(name.clone()));
                }
            }
            ExprKind::Index { obj, index } => {
                // Fast path for `<var>[<block-free index>]`: evaluate the
                // index, then read the env slot by reference (IndexVar)
                // instead of cloning the whole collection via LoadVar.
                // No Block in the index subtree means no Assign can run
                // during index evaluation, so the slot cannot change.
                let fast_var = match &obj.kind {
                    ExprKind::Var(vname) if self.is_bound(vname) && !expr_contains_block(index) => Some(vname.clone()),
                    _ => None,
                };
                match fast_var {
                    Some(vname) => {
                        self.compile_expr(index);
                        self.emit(Instr::IndexVar(vname));
                    }
                    None => {
                        self.compile_expr(obj);
                        self.compile_expr(index);
                        self.emit(Instr::Index);
                    }
                }
            }
            ExprKind::RecordLit { ty, fields, spread } => {
                let tyname = ty.clone().unwrap_or_else(|| "Anonymous".to_string());
                match spread {
                    Some(sp) => {
                        self.compile_expr(sp);
                        self.emit(Instr::RecordFromSpread { ty: tyname });
                        for (fname, fexpr) in fields {
                            self.compile_expr(fexpr);
                            self.emit(Instr::RecordSet(fname.clone()));
                        }
                    }
                    None => {
                        let mut names = vec![];
                        for (fname, fexpr) in fields {
                            self.compile_expr(fexpr);
                            names.push(fname.clone());
                        }
                        self.emit(Instr::MakeRecord { ty: tyname, names });
                    }
                }
            }
            ExprKind::Lambda { params, body, effects } => {
                self.emit(Instr::MakeClosure(ClosureTemplate {
                    params: params.clone(),
                    body: (**body).clone(),
                    effects: effects.clone(),
                }));
            }
            ExprKind::Try(inner) => {
                self.compile_expr(inner);
                self.emit(Instr::TryPropagate);
            }
            ExprKind::For { var, iter, body } => {
                self.for_counter += 1;
                let n = self.for_counter;
                let iter_var = format!("\u{1}iter{}", n);
                let idx_var = format!("\u{1}idx{}", n);
                self.emit(Instr::EnterScope);
                self.push_scope();
                self.compile_expr(iter);
                self.emit(Instr::ForInit { iter_var: iter_var.clone(), idx_var: idx_var.clone() });
                self.define(var);
                let loop_head = self.instrs.len();
                let fn_idx = self.emit(Instr::ForNext {
                    var: var.clone(),
                    iter_var: iter_var.clone(),
                    idx_var: idx_var.clone(),
                    exit_jump: usize::MAX,
                });
                self.compile_expr(body);
                self.emit(Instr::Pop);
                self.emit(Instr::Jump(loop_head));
                let exit_label = self.instrs.len();
                self.patch_for_exit(fn_idx, exit_label);
                self.pop_scope();
                self.emit(Instr::ExitScope);
                self.emit(Instr::Unit);
            }
            ExprKind::While { cond, body } => {
                let loop_head = self.instrs.len();
                self.compile_expr(cond);
                let jf = self.emit(Instr::JumpIfFalse(usize::MAX));
                self.compile_expr(body);
                self.emit(Instr::Pop);
                self.emit(Instr::Jump(loop_head));
                let exit_label = self.instrs.len();
                self.patch_jump(jf, exit_label);
                self.emit(Instr::Unit);
            }
            ExprKind::Return(inner) => {
                self.compile_expr(inner);
                self.emit(Instr::ReturnValue);
            }
            ExprKind::Spawn(inner) => {
                self.emit(Instr::NextSpawnId);
                match &inner.kind {
                    ExprKind::Call { .. } => {
                        self.compile_expr(inner);
                        self.emit(Instr::Pop);
                    }
                    _ => {
                        self.compile_expr(inner);
                        self.emit(Instr::SpawnCall);
                    }
                }
            }
        }
    }
}

// ---------- VM runtime ----------

struct Vm {
    prog: Program,
    types: HashMap<String, TypeDecl>,
    variants: HashMap<String, (String, VariantDecl)>,
    fns: HashMap<String, FnDecl>,
    chunks: HashMap<String, Chunk>,
    closure_cache: Mutex<HashMap<String, Rc<Chunk>>>,
    spawn_counter: AtomicI64,
}

fn flow_underflow() -> Flow {
    Flow::Fail("stack underflow".into())
}

fn pop_stack(stack: &mut Vec<Value>) -> R<Value> {
    stack.pop().ok_or_else(flow_underflow)
}

fn drain_values(stack: &mut Vec<Value>, n: usize) -> R<Vec<Value>> {
    if stack.len() < n { return Err(flow_underflow()); }
    let start = stack.len() - n;
    Ok(stack.drain(start..).collect())
}

/// Pop `argc` arg values (+ callee if `has_callee`) and split positional/named.
fn pop_call_parts(
    stack: &mut Vec<Value>,
    argc: usize,
    named: &[Option<String>],
    has_callee: bool,
) -> R<(Option<Value>, Vec<Value>, Vec<(String, Value)>)> {
    let vals = drain_values(stack, argc)?;
    let mut pos = vec![];
    let mut named_pairs = vec![];
    for (i, v) in vals.into_iter().enumerate() {
        match named.get(i).cloned().flatten() {
            Some(n) => named_pairs.push((n, v)),
            None => pos.push(v),
        }
    }
    let callee = if has_callee { Some(pop_stack(stack)?) } else { None };
    Ok((callee, pos, named_pairs))
}

impl Vm {
    fn new(prog: Program, chunks: HashMap<String, Chunk>) -> Self {
        let types = prog.type_map();
        let variants = prog.variant_map();
        let fns = prog.fn_map();
        Self {
            prog,
            types,
            variants,
            fns,
            chunks,
            closure_cache: Mutex::new(HashMap::new()),
            spawn_counter: AtomicI64::new(0),
        }
    }

    fn next_spawn_id(&self) -> i64 {
        self.spawn_counter.fetch_add(1, AtomicOrdering::Relaxed) + 1
    }

    fn run_main(&self) -> Result<Value, String> {
        if !self.fns.contains_key("main") {
            return Err("no fn main() found — fix: add `fn main() { ... }`".into());
        }
        match self.call_value_vm(Value::UserFn("main".into()), vec![], vec![], &[]) {
            Ok(v) => Ok(v),
            Err(Flow::Fail(m)) => Err(m),
            Err(Flow::Return(v)) => Ok(v),
            Err(Flow::ErrVal(v)) => Ok(v),
        }
    }

    fn load_var(&self, name: &str, env: &VEnv) -> R<Value> {
        if let Some((_, v, _)) = env.iter().rev().find(|(n, _, _)| n == name) {
            return Ok(v.clone());
        }
        if self.fns.contains_key(name) { return Ok(Value::UserFn(name.into())); }
        if let Some((ty, _)) = self.variants.get(name) {
            return Ok(nullary_variant(ty, name));
        }
        if let Some(v) = nullary_builtin_variant(name) { return Ok(v); }
        if builtin_variant_ty(name).is_some() { return Ok(Value::Builtin(name.into())); }
        if is_builtin_name(name) { return Ok(Value::Builtin(name.into())); }
        fail(format!("unknown name '{}' — fix: define it or check the spelling", name))
    }

    fn closure_chunk(&self, cl: &ClosureVal) -> Rc<Chunk> {
        let cap_names: Vec<String> = cl.env.iter().map(|(n, _)| n.clone()).collect();
        let key = format!(
            "{:?}|{:?}|{:?}|{}|{}",
            cl.params,
            cl.body,
            cl.effects,
            cap_names.join(","),
            cl.params.iter().map(|p| p.name.clone()).collect::<Vec<_>>().join(",")
        );
        if let Some(c) = self.closure_cache.lock().unwrap().get(&key) { return c.clone(); }
        let mut initial: Vec<String> = cl.env.iter().map(|(n, _)| n.clone()).collect();
        for p in &cl.params { initial.push(p.name.clone()); }
        let mut compiler = Compiler::new(&self.prog, initial);
        compiler.compile_expr(&cl.body);
        let chunk = Rc::new(Chunk { instrs: compiler.instrs, params: cl.params.clone() });
        self.closure_cache.lock().unwrap().insert(key, chunk.clone());
        chunk
    }

    fn call_value_vm(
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
                let chunk = match self.chunks.get(&name) {
                    Some(c) => c,
                    None => return fail(format!("unknown function '{}' — fix: define it at top level", name)),
                };
                match self.execute_chunk(chunk, &mut venv) {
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
                let chunk = self.closure_chunk(&rc);
                match self.execute_chunk(&chunk, &mut venv) {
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
                    let _ = self.call_value_vm(target, vec![], vec![], &[])?;
                    return Ok(Value::Int(id));
                }
                if let Some(ty) = builtin_variant_ty(&name) {
                    return Ok(construct_variant(ty, &name, None, pos, named));
                }
                let mut all = pos;
                all.extend(named.into_iter().map(|(_, v)| v));
                if is_callback_builtin(&name) {
                    let mut vm_call = |f: Value, a: Vec<Value>| self.call_value_vm(f, a, vec![], &[]);
                    return callback_builtin(&name, &all, &mut vm_call);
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

    fn execute_chunk(&self, chunk: &Chunk, env: &mut VEnv) -> R<Value> {
        let mut stack: Vec<Value> = vec![];
        let mut scopes: Vec<usize> = vec![];
        let mut pc: usize = 0;
        while pc < chunk.instrs.len() {
            let instr = &chunk.instrs[pc];
            pc += 1;
            match instr {
                Instr::Const(v) => stack.push(v.clone()),
                Instr::Unit => stack.push(unit_value()),
                Instr::LoadVar(name) => {
                    let v = self.load_var(name, env)?;
                    stack.push(v);
                }
                Instr::DefineVar(name, mutable) => {
                    let v = pop_stack(&mut stack)?;
                    env.push((name.clone(), v, *mutable));
                }
                Instr::AssignVar(name) => {
                    let v = pop_stack(&mut stack)?;
                    assign_to_env(env, name, v)?;
                }
                Instr::InPlaceAssign { name, op, argc } => {
                    let name = name.clone();
                    let op = op.clone();
                    let vals = drain_values(&mut stack, *argc)?;
                    inplace_assign(env, &name, &op, &vals)?;
                }
                Instr::IndexVar(name) => {
                    let idx = pop_stack(&mut stack)?;
                    match env.iter().rev().find(|(n, _, _)| n == name.as_str()) {
                        Some((_, slot, _)) => {
                            let r = index_access(slot, &idx)?;
                            stack.push(r);
                        }
                        None => return fail(format!("unknown name '{}' — fix: define it or check the spelling", name)),
                    }
                }
                Instr::Pop => { let _ = stack.pop(); }
                Instr::Dup => {
                    let v = stack.last().cloned().ok_or_else(flow_underflow)?;
                    stack.push(v);
                }
                Instr::EnterScope => scopes.push(env.len()),
                Instr::ExitScope => {
                    if let Some(m) = scopes.pop() { env.truncate(m); }
                }
                Instr::Jump(t) => { pc = *t; }
                Instr::JumpIfFalse(t) => {
                    let v = pop_stack(&mut stack)?;
                    if !v.truthy()? { pc = *t; }
                }
                Instr::JumpIfTrue(t) => {
                    let v = pop_stack(&mut stack)?;
                    if v.truthy()? { pc = *t; }
                }
                Instr::Call { argc, named, type_args } => {
                    let argc = *argc;
                    let named = named.clone();
                    let type_args = type_args.clone();
                    let (callee, pos, named_pairs) = pop_call_parts(&mut stack, argc, &named, true)?;
                    let r = self.call_value_vm(callee.unwrap(), pos, named_pairs, &type_args)?;
                    stack.push(r);
                }
                Instr::CallBuiltin { name, argc, named, type_args } => {
                    let name = name.clone();
                    let argc = *argc;
                    let named = named.clone();
                    let type_args = type_args.clone();
                    let (_, pos, named_pairs) = pop_call_parts(&mut stack, argc, &named, false)?;
                    let r = self.call_value_vm(Value::Builtin(name), pos, named_pairs, &type_args)?;
                    stack.push(r);
                }
                Instr::CallVariant { ty, name, argc, named } => {
                    let ty = ty.clone();
                    let name = name.clone();
                    let argc = *argc;
                    let named = named.clone();
                    let (_, pos, named_pairs) = pop_call_parts(&mut stack, argc, &named, false)?;
                    let decl = self.variants.get(&name).map(|(_, d)| d.clone());
                    stack.push(construct_variant(&ty, &name, decl.as_ref(), pos, named_pairs));
                }
                Instr::MakeClosure(tmpl) => {
                    let snapshot: Vec<(String, Value)> = env.iter().map(|(n, v, _)| (n.clone(), v.clone())).collect();
                    stack.push(Value::Closure(Rc::new(ClosureVal {
                        params: tmpl.params.clone(),
                        body: tmpl.body.clone(),
                        env: snapshot,
                        effects: tmpl.effects.clone(),
                    })));
                }
                Instr::MakeList(n) => {
                    let vals = drain_values(&mut stack, *n)?;
                    stack.push(Value::List(vals));
                }
                Instr::MakeMap(n) => {
                    let vals = drain_values(&mut stack, 2 * *n)?;
                    let mut pairs = vec![];
                    let mut it = vals.into_iter();
                    while let (Some(k), Some(v)) = (it.next(), it.next()) { pairs.push((k, v)); }
                    stack.push(Value::Map(pairs));
                }
                Instr::MakeRecord { ty, names } => {
                    let ty = ty.clone();
                    let names = names.clone();
                    let vals = drain_values(&mut stack, names.len())?;
                    let fields = names.into_iter().zip(vals.into_iter()).collect();
                    stack.push(Value::Record { ty, fields });
                }
                Instr::RecordFromSpread { ty } => {
                    let ty = ty.clone();
                    let v = pop_stack(&mut stack)?;
                    let fields = spread_fields(&v)?;
                    stack.push(Value::Record { ty, fields });
                }
                Instr::RecordSet(name) => {
                    let name = name.clone();
                    let v = pop_stack(&mut stack)?;
                    match stack.last_mut() {
                        Some(Value::Record { fields, .. }) => {
                            if let Some(slot) = fields.iter_mut().find(|(n, _)| *n == name) {
                                slot.1 = v;
                            } else {
                                fields.push((name, v));
                            }
                        }
                        _ => return Err(Flow::Fail("internal: RecordSet on non-record".into())),
                    }
                }
                Instr::Index => {
                    let idx = pop_stack(&mut stack)?;
                    let obj = pop_stack(&mut stack)?;
                    stack.push(index_access(&obj, &idx)?);
                }
                Instr::Field(name) => {
                    let obj = pop_stack(&mut stack)?;
                    stack.push(field_access(&obj, name)?);
                }
                Instr::Binary(op) => {
                    let r = pop_stack(&mut stack)?;
                    let l = pop_stack(&mut stack)?;
                    stack.push(arith(op, l, r)?);
                }
                Instr::Unary(op) => {
                    let v = pop_stack(&mut stack)?;
                    stack.push(unary_op(op, v)?);
                }
                Instr::ToText => {
                    let v = pop_stack(&mut stack)?;
                    stack.push(Value::Text(v.display()));
                }
                Instr::MatchPattern { pattern, fail_jump } => {
                    let v = pop_stack(&mut stack)?;
                    let mut bindings: Vec<(String, Value)> = vec![];
                    if pattern_match(pattern, &v, &mut bindings) {
                        for (n, val) in bindings { env.push((n, val, false)); }
                    } else {
                        if let Some(m) = scopes.pop() { env.truncate(m); }
                        pc = *fail_jump;
                    }
                }
                Instr::SwapPop => {
                    let top = pop_stack(&mut stack)?;
                    let _second = pop_stack(&mut stack)?;
                    stack.push(top);
                }
                Instr::TryPropagate => {
                    let v = pop_stack(&mut stack)?;
                    let inner = try_unwrap(v)?;
                    stack.push(inner);
                }
                Instr::ReturnValue => {
                    let v = pop_stack(&mut stack)?;
                    return Err(Flow::Return(v));
                }
                Instr::Fail(msg) => {
                    return Err(Flow::Fail(msg.clone()));
                }
                Instr::ForInit { iter_var, idx_var } => {
                    let iter_var = iter_var.clone();
                    let idx_var = idx_var.clone();
                    let v = pop_stack(&mut stack)?;
                    // Take ownership of the iterated list (no extra full clone).
                    let items = match v {
                        Value::List(xs) => xs,
                        Value::Text(s) => s.chars().map(|c| Value::Text(c.to_string())).collect(),
                        other => return Err(for_items(&other).unwrap_err()),
                    };
                    env.push((iter_var, Value::List(items), false));
                    env.push((idx_var, Value::Int(0), true));
                }
                Instr::ForNext { var, iter_var, idx_var, exit_jump } => {
                    // Locate the hidden slots in place (they sit near the top of
                    // the env: body scopes truncate each iteration) and index
                    // into the stored list. Never clone the whole list here —
                    // that was O(n) per iteration, i.e. O(n^2) overall.
                    let marker = scopes.last().copied().unwrap_or(0);
                    let iter_pos = env.iter().rposition(|(n, _, _)| n == iter_var.as_str());
                    let idx_pos = env.iter().rposition(|(n, _, _)| n == idx_var.as_str());
                    let (iter_pos, idx_pos) = match (iter_pos, idx_pos) {
                        (Some(a), Some(b)) => (a, b),
                        _ => return Err(Flow::Fail("internal: for iterator missing".into())),
                    };
                    let idx = env[idx_pos].1.as_int().unwrap_or(0);
                    let items_len = match &env[iter_pos].1 {
                        Value::List(xs) => xs.len(),
                        _ => return Err(Flow::Fail("internal: for iterator missing".into())),
                    };
                    if idx < 0 || (idx as usize) >= items_len {
                        pc = *exit_jump;
                    } else {
                        let item = match &env[iter_pos].1 {
                            Value::List(xs) => xs[idx as usize].clone(),
                            _ => unreachable!(),
                        };
                        env[idx_pos].1 = Value::Int(idx + 1);
                        // Reuse the loop variable's existing slot in place.
                        match env.iter().rposition(|(n, _, _)| n == var.as_str()).filter(|&p| p >= marker) {
                            Some(pos) => { env[pos].1 = item; env[pos].2 = false; }
                            None => env.push((var.clone(), item, false)),
                        }
                    }
                }
                Instr::NextSpawnId => {
                    let id = self.next_spawn_id();
                    stack.push(Value::Int(id));
                }
                Instr::SpawnCall => {
                    let f = pop_stack(&mut stack)?;
                    let _ = self.call_value_vm(f, vec![], vec![], &[])?;
                }
            }
        }
        Ok(stack.pop().unwrap_or_else(unit_value))
    }
}
