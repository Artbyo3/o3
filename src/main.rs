mod ast;
mod interp;
mod native;
mod syntax;
mod types;
mod value;
mod vm;

use ast::*;
use std::io::{BufRead, Write};
use std::path::{Path, PathBuf};
use std::time::Instant;

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let code = real_main(&args);
    std::process::exit(code);
}

fn usage() -> &'static str {
    "o3 â€” a statically typed, pure-by-default programming language\n\nUSAGE:\n  o3 run <file.o3> [--backend interp|vm]   run a program (VM by default, instant start)\n  o3 build <file.o3> [-o <out>] [--profile] [--wasm]   build optimized native binary (or WASM module)\n  o3 check <file.o3> [--json]               type/effect check with fixes\n  o3 fmt <file.o3> [--check]                canonical format (formatter is part of the language)\n  o3 test [dir]                             run conformance suite (*.o3 + *.expected)\n  o3 bench                                  run benchmark suite (bench/)\n  o3 repl                                   interactive loop\n  o3 doc                                    stdlib documentation\n  o3 mcp                                    MCP server over stdio for AI agents\n  o3 --version | --help\n"
}

fn real_main(args: &[String]) -> i32 {
    if args.len() < 2 { print!("{}", usage()); return 0; }
    match args[1].as_str() {
        "--help" | "-h" | "help" => { print!("{}", usage()); 0 }
        "--version" | "-V" | "version" => { println!("o3 0.1.0 ({} {})", std::env::consts::OS, std::env::consts::ARCH); 0 }
        "run" => cmd_run(&args[2..]),
        "check" => cmd_check(&args[2..]),
        "fmt" => cmd_fmt(&args[2..]),
        "build" => cmd_build(&args[2..]),
        "test" => cmd_test(&args[2..]),
        "bench" => cmd_bench(&args[2..]),
        "repl" => cmd_repl(),
        "doc" => cmd_doc(&args[2..]),
        "mcp" => cmd_mcp(),
        other => { eprintln!("o3: unknown command '{}'\n\n{}", other, usage()); 2 }
    }
}

fn flag(args: &[String], name: &str) -> bool { args.iter().any(|a| a == name) }
fn opt(args: &[String], name: &str) -> Option<String> {
    args.windows(2).find(|w| w[0] == name).map(|w| w[1].clone())
}
fn first_file(args: &[String]) -> Option<String> {
    args.iter().find(|a| !a.starts_with('-')).cloned()
}

fn load_program(path: &str) -> Result<(Program, String), i32> {
    let src = match std::fs::read_to_string(path) {
        Ok(s) => s,
        Err(e) => { eprintln!("o3: cannot read {}: {}", path, e); return Err(1); }
    };
    let prog = match syntax::parse_program(&src, path) {
        Ok(p) => p,
        Err(d) => { eprintln!("{}", d.render(&src)); return Err(1); }
    };
    let base = Path::new(path).parent().map(|p| p.to_path_buf()).unwrap_or_else(|| PathBuf::from("."));
    match resolve_imports(prog, &base, &mut Vec::new()) {
        Ok(p) => Ok((p, src)),
        Err(msg) => { eprintln!("o3: {}", msg); Err(1) }
    }
}

fn resolve_imports(prog: Program, base: &Path, seen: &mut Vec<PathBuf>) -> Result<Program, String> {
    let mut types: Vec<TypeDecl> = vec![];
    let mut fns: Vec<FnDecl> = vec![];
    for imp in &prog.imports {
        let mut candidates = vec![
            base.join(format!("{}.o3", imp)),
            base.join(imp),
            PathBuf::from("std").join(format!("{}.o3", imp.trim_start_matches("std/"))),
            PathBuf::from(format!("{}.o3", imp)),
            PathBuf::from(imp),
        ];
        // Also search std/ relative to the o3 executable (target/<profile>/o3 -> repo root,
        // or a loose binary sitting next to std/).
        if let Ok(exe) = std::env::current_exe() {
            if let Some(dir) = exe.parent() {
                candidates.push(dir.join("std").join(format!("{}.o3", imp.trim_start_matches("std/"))));
                if let Some(root) = dir.parent().and_then(|p| p.parent()) {
                    candidates.push(root.join("std").join(format!("{}.o3", imp.trim_start_matches("std/"))));
                }
            }
        }
        let found = candidates.iter().find(|c| c.exists()).cloned()
            .ok_or_else(|| format!("cannot find import '{}' (looked in {}) â€” fix: create the file or fix the import path", imp, base.display()))?;
        let canon = found.canonicalize().unwrap_or(found.clone());
        if seen.contains(&canon) { continue; }
        seen.push(canon.clone());
        let src = std::fs::read_to_string(&found).map_err(|e| format!("cannot read import {}: {}", found.display(), e))?;
        let sub = syntax::parse_program(&src, &found.display().to_string()).map_err(|d| d.message.clone())?;
        let sub_base = found.parent().map(|p| p.to_path_buf()).unwrap_or_else(|| PathBuf::from("."));
        let sub = resolve_imports(sub, &sub_base, seen)?;
        types.extend(sub.types);
        fns.extend(sub.fns);
    }
    let mut out = prog;
    out.types = { let mut v = types; v.extend(out.types.drain(..)); v };
    out.fns = { let mut v = fns; v.extend(out.fns.drain(..)); v };
    Ok(out)
}

fn check_or_report(prog: &Program, src: &str, json: bool) -> i32 {
    let diags = types::check(prog);
    let errs: Vec<_> = diags.iter().filter(|d| d.severity == "error").collect();
    if json {
        let items: Vec<String> = diags.iter().map(|d| d.to_json()).collect();
        println!("{{\"ok\":{},\"diagnostics\":[{}]}}", errs.is_empty(), items.join(","));
    } else {
        for d in &diags { eprint!("{}", d.render(src)); }
    }
    if errs.is_empty() { 0 } else { 1 }
}

fn cmd_run(args: &[String]) -> i32 {
    let t0 = Instant::now();
    let Some(file) = first_file(args) else { eprintln!("usage: o3 run <file.o3>"); return 2; };
    let (prog, src) = match load_program(&file) { Ok(v) => v, Err(c) => return c };
    if check_or_report(&prog, &src, false) != 0 { return 1; }
    let backend = opt(args, "--backend").unwrap_or_else(|| "vm".into());
    let result = run_with_backend(&prog, &backend);
    match result {
        Ok(_v) => { let ms = t0.elapsed().as_millis(); eprintln!("(o3 run: {} ms)", ms); 0 }
        Err(msg) => { eprintln!("o3: runtime error: {}", msg); 1 }
    }
}

pub fn run_with_backend(prog: &Program, backend: &str) -> Result<value::Value, String> {
    match backend {
        "interp" | "interpreter" => interp::Interpreter::new(prog.clone()).run_main(),
        "vm" | "bytecode" => vm::compile_and_run(prog),
        other => Err(format!("unknown backend '{}' (use interp or vm)", other)),
    }
}

fn cmd_check(args: &[String]) -> i32 {
    let json = flag(args, "--json");
    let Some(file) = first_file(args) else { eprintln!("usage: o3 check <file.o3> [--json]"); return 2; };
    // For --json, parse errors are also JSON.
    let src = match std::fs::read_to_string(&file) { Ok(s) => s, Err(e) => {
        if json { println!("{{\"ok\":false,\"diagnostics\":[{{\"code\":\"E_IO\",\"severity\":\"error\",\"message\":{},\"file\":{},\"line\":0,\"column\":0,\"span\":{{\"start\":0,\"end\":0}},\"fix\":\"check the file path\"}}]}}", json_str(&e.to_string()), json_str(&file)); }
        else { eprintln!("o3: cannot read {}: {}", file, e); } return 1; } };
    let prog = match syntax::parse_program(&src, &file) {
        Ok(p) => p,
        Err(d) => {
            if json { println!("{{\"ok\":false,\"diagnostics\":[{}]}}", d.to_json()); } else { eprint!("{}", d.render(&src)); }
            return 1;
        }
    };
    let base = Path::new(&file).parent().map(|p| p.to_path_buf()).unwrap_or_else(|| PathBuf::from("."));
    let prog = match resolve_imports(prog, &base, &mut Vec::new()) { Ok(p) => p, Err(m) => {
        if json { let d = Diagnostic::new("E_IMPORT", m, &file, Span::default()); println!("{{\"ok\":false,\"diagnostics\":[{}]}}", d.to_json()); }
        else { eprintln!("o3: {}", m); } return 1; } };
    check_or_report(&prog, &src, json)
}

fn cmd_fmt(args: &[String]) -> i32 {
    let check_only = flag(args, "--check");
    let Some(file) = first_file(args) else { eprintln!("usage: o3 fmt <file.o3> [--check]"); return 2; };
    let src = match std::fs::read_to_string(&file) { Ok(s) => s, Err(e) => { eprintln!("o3: {}", e); return 1; } };
    let prog = match syntax::parse_program(&src, &file) { Ok(p) => p, Err(d) => { eprint!("{}", d.render(&src)); return 1; } };
    let formatted = syntax::format_program(&prog);
    if check_only {
        if formatted == src { 0 } else { eprintln!("o3 fmt: {} is not canonically formatted (run: o3 fmt {})", file, file); 1 }
    } else {
        match std::fs::write(&file, &formatted) { Ok(()) => 0, Err(e) => { eprintln!("o3: {}", e); 1 } }
    }
}

fn cmd_build(args: &[String]) -> i32 {
    let Some(file) = first_file(args) else { eprintln!("usage: o3 build <file.o3> [-o out] [--profile]"); return 2; };
    let (prog, src) = match load_program(&file) { Ok(v) => v, Err(c) => return c };
    if check_or_report(&prog, &src, false) != 0 { return 1; }
    let stem = Path::new(&file).file_stem().map(|s| s.to_string_lossy().into_owned()).unwrap_or_else(|| "a.out".into());
    let wasm = flag(args, "--wasm");
    let out = opt(args, "-o").or_else(|| opt(args, "--out")).unwrap_or_else(|| {
        if wasm { format!("{}.wasm", stem) }
        else if cfg!(windows) { format!("{}.exe", stem) } else { stem.clone() }
    });
    let opts = native::BuildOpts { parallel: !flag(args, "--no-parallel"), profile: flag(args, "--profile"), wasm };
    if let Some(rust_out) = opt(args, "--emit-rust") {
        match native::generate_rust(&prog, &types::analyze(&prog).1, &opts) {
            Ok(code) => { if let Err(e) = std::fs::write(&rust_out, code) { eprintln!("o3: {}", e); return 1; } }
            Err(m) => { eprintln!("o3: {}", m); return 1; }
        }
    }
    match native::build_native(&prog, &types::analyze(&prog).1, Path::new(&out), &opts) {
        Ok(()) => { println!("built {}", out); 0 }
        Err(m) => { eprintln!("o3: native build failed: {}", m); 1 }
    }
}

fn cmd_test(args: &[String]) -> i32 {
    let dir = first_file(args).unwrap_or_else(|| "tests/conformance".into());
    let mut files: Vec<PathBuf> = vec![];
    collect_o3(Path::new(&dir), &mut files);
    files.sort();
    if files.is_empty() { eprintln!("o3 test: no .o3 files in {}", dir); return 1; }
    let exe = std::env::current_exe().unwrap_or_else(|_| PathBuf::from("o3"));
    let (mut passed, mut failed) = (0usize, 0usize);
    for f in &files {
        let expected_path = f.with_extension("expected");
        let expected = std::fs::read_to_string(&expected_path).unwrap_or_default();
        let has_expected = expected_path.exists();
        for backend in ["vm", "interp"] {
            let out = std::process::Command::new(&exe).arg("run").arg(f).arg("--backend").arg(backend).output();
            match out {
                Ok(o) => {
                    let stdout = String::from_utf8_lossy(&o.stdout).into_owned();
                    let ok = o.status.success() && (!has_expected || stdout.trim() == expected.trim());
                    if ok { passed += 1; println!("PASS {} [{}]", f.display(), backend); }
                    else {
                        failed += 1;
                        println!("FAIL {} [{}]", f.display(), backend);
                        eprintln!("  status: {:?}\n  stdout:\n{}\n  stderr:\n{}\n  expected:\n{}", o.status.code(), stdout, String::from_utf8_lossy(&o.stderr), expected);
                    }
                }
                Err(e) => { failed += 1; eprintln!("FAIL {} [{}]: cannot spawn o3: {}", f.display(), backend, e); }
            }
        }
    }
    println!("o3 test: {} passed, {} failed", passed, failed);
    if failed == 0 { 0 } else { 1 }
}

fn collect_o3(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(rd) = std::fs::read_dir(dir) else { return };
    for e in rd.flatten() {
        let p = e.path();
        if p.is_dir() {
            if p.file_name().map(|n| n == "negative").unwrap_or(false) { continue; }
            collect_o3(&p, out);
        }
        else if p.extension().map(|x| x == "o3").unwrap_or(false) { out.push(p); }
    }
}

fn cmd_bench(_args: &[String]) -> i32 {
    let script = Path::new("bench/run_bench.py");
    if script.exists() {
        match std::process::Command::new("python").arg(script).status() {
            Ok(s) => if s.success() { 0 } else { 1 },
            Err(e) => { eprintln!("o3 bench: cannot run python bench/run_bench.py: {}", e); 1 }
        }
    } else if Path::new("bench/RESULTS.md").exists() {
        print!("{}", std::fs::read_to_string("bench/RESULTS.md").unwrap_or_default()); 0
    } else { eprintln!("o3 bench: bench/ not found â€” see bench/README.md"); 1 }
}

fn cmd_repl() -> i32 {
    let stdin = std::io::stdin();
    let mut defs = Program::default();
    defs.file = "<repl>".into();
    let mut env: value::Env = vec![];
    eprintln!("o3 repl â€” type o3 expressions, `?` for help line, Ctrl-C / empty+EOF to quit");
    let mut line_no = 0usize;
    for line in stdin.lock().lines() {
        let Ok(line) = line else { break };
        line_no += 1;
        let t = line.trim();
        if t.is_empty() { continue; }
        if t == "?" { println!("let x = 1 + 2   (define values)   fn f(a: Int) -> Int {{ a * 2 }}   (define fns)   1 + 2   (evaluate)"); continue; }
        // try as declarations first
        match syntax::parse_program(&line, "<repl>") {
            Ok(mut p) if !p.fns.is_empty() || !p.types.is_empty() => {
                defs.types.append(&mut p.types); defs.fns.append(&mut p.fns);
                println!("defined");
                continue;
            }
            _ => {}
        }
        match syntax::parse_expr(&line) {
            Ok(expr) => {
                let interp = interp::Interpreter::new(defs.clone());
                match interp.eval_expr(&expr, &mut env) {
                    Ok(v) => {
                        if let value::Value::Variant { ty, .. } = &v { if ty == "Unit" { continue; } }
                        println!("{}", v.display());
                    }
                    Err(m) => eprintln!("error: {}", m),
                }
            }
            Err(d) => eprint!("{}", d.render(&line)),
        }
        let _ = line_no;
        let _ = std::io::stdout().flush();
    }
    0
}

fn cmd_doc(_args: &[String]) -> i32 {
    println!("# o3 standard library\n");
    let mut any = false;
    for dir in [PathBuf::from("std"), PathBuf::from("examples")] {
        let Ok(rd) = std::fs::read_dir(&dir) else { continue };
        let mut paths: Vec<_> = rd.flatten().map(|e| e.path()).filter(|p| p.extension().map(|x| x == "o3").unwrap_or(false)).collect();
        paths.sort();
        for p in paths {
            any = true;
            println!("## {}\n", p.display());
            let src = std::fs::read_to_string(&p).unwrap_or_default();
            if let Ok(prog) = syntax::parse_program(&src, &p.display().to_string()) {
                for t in &prog.types { println!("type {} â€” {}", t.name, t.doc.clone().unwrap_or_default()); }
                for f in &prog.fns {
                    println!("fn {}({}){} {}\n", f.name,
                        f.params.iter().map(|x| format!("{}: {}", x.name, x.ty.display())).collect::<Vec<_>>().join(", "),
                        f.ret.as_ref().map(|r| format!(" -> {}", r.display())).unwrap_or_default(),
                        f.doc.clone().unwrap_or_default());
                }
            }
        }
    }
    if !any { println!("(no std/ directory found from current directory)"); }
    println!("Builtins: print len push concat range sum min max abs sqrt floor to_text parse_int parse_float first last is_empty contains split join trim upper lower reverse keys values get insert json_encode json.decode fs.read_text time.now rand.int map filter fold any all find sort_by spawn");
    0
}

// ---------------- MCP (JSON-RPC over stdio, hand-rolled minimal JSON) ----------------
fn json_get_string(s: &str, key: &str) -> Option<String> {
    let pat = format!("\"{}\"", key);
    let mut i = 0;
    while let Some(pos) = s[i..].find(&pat) {
        let after = i + pos + pat.len();
        let rest = s[after..].trim_start();
        if let Some(rest) = rest.strip_prefix(':') {
            let rest = rest.trim_start();
            if let Some(v) = rest.strip_prefix('"') {
                return Some(json_unquote(v));
            } else if key == "id" {
                let end = rest.find(|c: char| c == ',' || c == '}').unwrap_or(rest.len());
                return Some(rest[..end].trim().to_string());
            }
        }
        i = after;
    }
    None
}
fn json_unquote(s: &str) -> String {
    let mut o = String::new();
    let mut prev_bs = false;
    for c in s.chars() {
        if prev_bs {
            match c { 'n' => o.push('\n'), 't' => o.push('\t'), 'r' => o.push('\r'), '"' => o.push('"'), '\\' => o.push('\\'), '/' => o.push('/'), _ => { o.push('\\'); o.push(c); } }
            prev_bs = false;
        } else if c == '\\' { prev_bs = true; }
        else if c == '"' { break; }
        else { o.push(c); }
    }
    o
}

fn cmd_mcp() -> i32 {
    let stdin = std::io::stdin();
    let stdout = std::io::stdout();
    // NOTE: do not hold a StdoutLock across request handling â€” the interpreter
    // prints from a spawned thread, which would deadlock on the held lock.
    let mut out = std::io::BufWriter::new(stdout);
    for line in stdin.lock().lines() {
        let Ok(line) = line else { break };
        if line.trim().is_empty() { continue; }
        let id = json_get_string(&line, "id").unwrap_or_else(|| "null".into());
        let method = json_get_string(&line, "method").unwrap_or_default();
        let resp = match method.as_str() {
            "initialize" => format!("{{\"jsonrpc\":\"2.0\",\"id\":{},\"result\":{{\"protocolVersion\":\"2024-11-05\",\"capabilities\":{{\"tools\":{{}}}},\"serverInfo\":{{\"name\":\"o3\",\"version\":\"0.1.0\"}}}}}}",
                if id == "null" { id.clone() } else { json_str(&id) }),
            "tools/list" => format!("{{\"jsonrpc\":\"2.0\",\"id\":{},\"result\":{{\"tools\":[{}]}}}}",
                if id == "null" { id.clone() } else { json_str(&id) }, mcp_tools_json()),
            "tools/call" => {
                let name = json_get_string(&line, "name").unwrap_or_default();
                let result = mcp_call(&name, &line);
                format!("{{\"jsonrpc\":\"2.0\",\"id\":{},\"result\":{{\"content\":[{{\"type\":\"text\",\"text\":{}}}]}}}}",
                    if id == "null" { id.clone() } else { json_str(&id) }, json_str(&result))
            }
            "ping" => format!("{{\"jsonrpc\":\"2.0\",\"id\":{},\"result\":{{}}}}", if id == "null" { id.clone() } else { json_str(&id) }),
            _ => format!("{{\"jsonrpc\":\"2.0\",\"id\":{},\"error\":{{\"code\":-32601,\"message\":{}}}}}", if id == "null" { id.clone() } else { json_str(&id) }, json_str(&format!("unknown method {}", method))),
        };
        let _ = writeln!(out, "{}", resp);
        let _ = out.flush();
    }
    0
}

fn mcp_tools_json() -> &'static str {
    concat!(
        "{\"name\":\"o3_check\",\"description\":\"Type/effect check o3 source; returns JSON diagnostics with fixes\",\"inputSchema\":{\"type\":\"object\",\"properties\":{\"source\":{\"type\":\"string\"},\"file\":{\"type\":\"string\"}}}}",
        ",{\"name\":\"o3_format\",\"description\":\"Canonically format o3 source\",\"inputSchema\":{\"type\":\"object\",\"properties\":{\"source\":{\"type\":\"string\"}}}}",
        ",{\"name\":\"o3_run\",\"description\":\"Run o3 source (must define main) and return output\",\"inputSchema\":{\"type\":\"object\",\"properties\":{\"source\":{\"type\":\"string\"}}}}",
        ",{\"name\":\"o3_symbols\",\"description\":\"List type/fn symbols in o3 source\",\"inputSchema\":{\"type\":\"object\",\"properties\":{\"source\":{\"type\":\"string\"}}}}"
    )
}

fn mcp_call(name: &str, line: &str) -> String {
    let source = json_get_string(line, "source").unwrap_or_default();
    match name {
        "o3_check" => {
            let file = json_get_string(line, "file").unwrap_or_else(|| "<mcp>".into());
            match syntax::parse_program(&source, &file) {
                Ok(p) => {
                    let diags = types::check(&p);
                    let errs = diags.iter().filter(|d| d.severity == "error").count();
                    format!("{{\"ok\":{},\"diagnostics\":[{}]}}", errs == 0, diags.iter().map(|d| d.to_json()).collect::<Vec<_>>().join(","))
                }
                Err(d) => format!("{{\"ok\":false,\"diagnostics\":[{}]}}", d.to_json()),
            }
        }
        "o3_format" => match syntax::parse_program(&source, "<mcp>") {
            Ok(p) => syntax::format_program(&p),
            Err(d) => format!("error: {}", d.message),
        },
        "o3_run" => {
            let tmp = std::env::temp_dir().join(format!("o3_mcp_{}.o3", std::process::id()));
            if std::fs::write(&tmp, &source).is_err() { return "error: cannot write temp file".into(); }
            // Run via a subprocess so the program's stdout is captured cleanly
            // (in-process prints would corrupt the JSON-RPC stream).
            let exe = std::env::current_exe().unwrap_or_else(|_| PathBuf::from("o3"));
            match std::process::Command::new(exe).arg("run").arg(&tmp).arg("--backend").arg("interp").output() {
                Ok(o) => {
                    let stdout = String::from_utf8_lossy(&o.stdout).into_owned();
                    if o.status.success() { stdout } else { format!("error: {}\n{}", String::from_utf8_lossy(&o.stderr), stdout) }
                }
                Err(e) => format!("error: cannot spawn o3: {}", e),
            }
        }
        "o3_symbols" => match syntax::parse_program(&source, "<mcp>") {
            Ok(p) => {
                let mut parts = vec![];
                for t in &p.types { parts.push(format!("type {}", t.name)); }
                for f in &p.fns { parts.push(format!("fn {}({})", f.name, f.params.iter().map(|x| x.name.clone()).collect::<Vec<_>>().join(", "))); }
                parts.join("\n")
            }
            Err(d) => format!("error: {}", d.message),
        },
        _ => format!("error: unknown tool {}", name),
    }
}
