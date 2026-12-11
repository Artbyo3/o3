//! Lexer + parser + canonical formatter.
//!
//! The parser works directly on the character stream (index-based, with
//! backtracking by snapshot) instead of a token list. That makes string
//! interpolation with nested strings/braces natural: at `{` inside a string
//! we simply parse a full expression and then expect the closing `}`.

use crate::ast::*;
use crate::value::fmt_float;
use std::collections::HashSet;

// =====================================================================
// Public API
// =====================================================================

pub fn parse_program(src: &str, file: &str) -> Result<Program, Diagnostic> {
    let mut p = Parser::new(src, file);
    p.parse_program_inner()
}

pub fn parse_expr(src: &str) -> Result<Expr, Diagnostic> {
    let mut p = Parser::new(src, "<expr>");
    p.skip_ws_comments();
    // REPL convenience: `let x = 1`, `x = 2`, ... parse as a synthetic block.
    let word = p.current_word();
    if word.as_deref() == Some("let") || word.as_deref() == Some("var") || p.assignment_ahead() {
        let (stmts, tail) = p.parse_block_contents(false)?;
        p.skip_ws_comments();
        while p.peek() == Some(';') {
            p.pos += 1;
            p.skip_ws_comments();
        }
        if !p.eof() {
            return Err(p.err_here(
                "unexpected trailing input after expression".to_string(),
                Some("remove the trailing characters"),
            ));
        }
        let span = if stmts.is_empty() && tail.is_none() {
            Span::new(0, src.len(), 1, 1)
        } else {
            p.span(0, p.pos)
        };
        return Ok(Expr::new(
            span,
            ExprKind::Block(stmts, tail),
        ));
    }
    let e = p.parse_expr_full()?;
    p.skip_ws_comments();
    while p.peek() == Some(';') {
        p.pos += 1;
        p.skip_ws_comments();
    }
    if !p.eof() {
        return Err(p.err_here(
            "unexpected trailing input after expression".to_string(),
            Some("remove the trailing characters, or start a new statement"),
        ));
    }
    Ok(e)
}

pub fn format_program(p: &Program) -> String {
    let mut sections: Vec<String> = Vec::new();
    if !p.imports.is_empty() {
        let lines: Vec<String> = p
            .imports
            .iter()
            .map(|i| format!("import {}", json_str(i)))
            .collect();
        sections.push(lines.join("\n"));
    }
    for t in &p.types {
        sections.push(fmt_type_decl(t));
    }
    for f in &p.fns {
        sections.push(fmt_fn_decl(f));
    }
    if sections.is_empty() {
        return String::new();
    }
    let mut out = sections.join("\n\n");
    out.push('\n');
    out
}

#[allow(dead_code)]
pub fn format_expr(e: &Expr) -> String {
    fmt_expr(e, 0, 0)
}

// =====================================================================
// Parser
// =====================================================================

type Snap = (usize, Vec<String>, usize);

struct Parser {
    chars: Vec<char>,
    byte_pos: Vec<usize>, // byte offset per char index (+ sentinel)
    line_col: Vec<(usize, usize)>, // (line, col) per char index (+ sentinel)
    pos: usize,
    file: String,
    pending_doc: Vec<String>,
    no_record: usize, // >0 while parsing a condition/scrutinee/binder header
    depth: usize,
}

enum NumLit {
    Int(i64),
    Float(f64),
}

impl Parser {
    fn new(src: &str, file: &str) -> Self {
        let chars: Vec<char> = src.chars().collect();
        let mut byte_pos: Vec<usize> = src.char_indices().map(|(i, _)| i).collect();
        byte_pos.push(src.len());
        let mut line_col: Vec<(usize, usize)> = Vec::with_capacity(chars.len() + 1);
        let (mut line, mut col) = (1usize, 1usize);
        for c in &chars {
            line_col.push((line, col));
            if *c == '\n' {
                line += 1;
                col = 1;
            } else {
                col += 1;
            }
        }
        line_col.push((line, col));
        Self {
            chars,
            byte_pos,
            line_col,
            pos: 0,
            file: file.to_string(),
            pending_doc: Vec::new(),
            no_record: 0,
            depth: 0,
        }
    }

    // ---- spans / diagnostics ----

    fn span(&self, a: usize, b: usize) -> Span {
        let a = a.min(self.chars.len());
        let b = b.min(self.chars.len());
        Span::new(
            self.byte_pos[a],
            self.byte_pos[b],
            self.line_col[a].0,
            self.line_col[a].1,
        )
    }

    fn err_at(&self, at: usize, msg: String, fix: Option<&str>) -> Diagnostic {
        let at = at.min(self.chars.len());
        let mut d = Diagnostic::new(
            "E_PARSE",
            msg,
            &self.file,
            self.span(at, (at + 1).min(self.chars.len())),
        );
        if let Some(f) = fix {
            d = d.with_fix(f.to_string());
        }
        d
    }

    fn err_here(&self, msg: String, fix: Option<&str>) -> Diagnostic {
        self.err_at(self.pos, msg, fix)
    }

    // ---- char helpers ----

    fn eof(&self) -> bool {
        self.pos >= self.chars.len()
    }

    fn peek(&self) -> Option<char> {
        self.chars.get(self.pos).copied()
    }

    fn peek_at(&self, off: usize) -> Option<char> {
        self.chars.get(self.pos + off).copied()
    }

    fn starts(&self, s: &str) -> bool {
        let sc: Vec<char> = s.chars().collect();
        if self.pos + sc.len() > self.chars.len() {
            return false;
        }
        self.chars[self.pos..self.pos + sc.len()] == sc[..]
    }

    fn starts_at(&self, i: usize, s: &str) -> bool {
        let sc: Vec<char> = s.chars().collect();
        if i + sc.len() > self.chars.len() {
            return false;
        }
        self.chars[i..i + sc.len()] == sc[..]
    }

    fn is_ident_start(c: char) -> bool {
        c.is_alphabetic() || c == '_'
    }

    fn is_ident_continue(c: char) -> bool {
        c.is_alphanumeric() || c == '_'
    }

    /// Pure scan: skip whitespace and // comments starting at index i.
    fn scan_ws_comments_at(&self, mut i: usize) -> usize {
        loop {
            if i < self.chars.len() && self.chars[i].is_whitespace() {
                i += 1;
            } else if self.starts_at(i, "//") {
                while i < self.chars.len() && self.chars[i] != '\n' {
                    i += 1;
                }
            } else {
                break;
            }
        }
        i
    }

    fn ident_at(&self, i: usize) -> Option<(String, usize)> {
        if i >= self.chars.len() || !Self::is_ident_start(self.chars[i]) {
            return None;
        }
        let mut j = i + 1;
        while j < self.chars.len() && Self::is_ident_continue(self.chars[j]) {
            j += 1;
        }
        Some((self.chars[i..j].iter().collect(), j))
    }

    fn skip_ws_comments(&mut self) {
        loop {
            match self.peek() {
                Some(c) if c.is_whitespace() => {
                    self.pos += 1;
                }
                Some('/') if self.starts("//") => {
                    let is_doc = self.starts("///") && !self.starts("////");
                    self.pos += 2;
                    let mut text = String::new();
                    if is_doc {
                        self.pos += 1; // third '/'
                    }
                    while let Some(c) = self.peek() {
                        if c == '\n' {
                            break;
                        }
                        text.push(c);
                        self.pos += 1;
                    }
                    if is_doc {
                        let t = text.strip_prefix(' ').unwrap_or(&text);
                        self.pending_doc.push(t.trim_end().to_string());
                    }
                }
                _ => break,
            }
        }
    }

    fn snapshot(&self) -> Snap {
        (self.pos, self.pending_doc.clone(), self.no_record)
    }

    fn restore(&mut self, s: Snap) {
        self.pos = s.0;
        self.pending_doc = s.1;
        self.no_record = s.2;
    }

    fn current_word(&mut self) -> Option<String> {
        self.skip_ws_comments();
        self.ident_at(self.pos).map(|(w, _)| w)
    }

    fn peek_keyword(&mut self, kw: &str) -> bool {
        self.current_word().as_deref() == Some(kw)
    }

    fn eat_keyword(&mut self, kw: &str) -> bool {
        if self.peek_keyword(kw) {
            self.pos += kw.chars().count();
            true
        } else {
            false
        }
    }

    fn eat_char(&mut self, c: char) -> bool {
        self.skip_ws_comments();
        if self.peek() == Some(c) {
            self.pos += 1;
            true
        } else {
            false
        }
    }

    fn expect_char(&mut self, c: char, what: &str) -> Result<usize, Diagnostic> {
        self.skip_ws_comments();
        let at = self.pos;
        if self.peek() == Some(c) {
            self.pos += 1;
            Ok(at)
        } else {
            Err(self.err_at(
                at,
                format!("expected '{}' {}", c, what),
                Some(Box::leak(format!("add '{}' {}", c, what).into_boxed_str())),
            ))
        }
    }

    fn expect_str(&mut self, s: &str, what: &str) -> Result<usize, Diagnostic> {
        self.skip_ws_comments();
        let at = self.pos;
        if self.starts(s) {
            self.pos += s.chars().count();
            Ok(at)
        } else {
            Err(self.err_at(
                at,
                format!("expected '{}' {}", s, what),
                Some(Box::leak(format!("add '{}' {}", s, what).into_boxed_str())),
            ))
        }
    }

    /// Read identifier at current pos (no skipping). Caller guarantees start.
    fn read_ident_here(&mut self) -> (String, usize) {
        let start = self.pos;
        while let Some(c) = self.peek() {
            if Self::is_ident_continue(c) {
                self.pos += 1;
            } else {
                break;
            }
        }
        (self.chars[start..self.pos].iter().collect(), start)
    }

    fn read_ident(&mut self, what: &str) -> Result<(String, usize), Diagnostic> {
        self.skip_ws_comments();
        match self.peek() {
            Some(c) if Self::is_ident_start(c) => Ok(self.read_ident_here()),
            _ => Err(self.err_here(
                format!("expected {}", what),
                Some("write a name here"),
            )),
        }
    }

    fn assignment_ahead(&mut self) -> bool {
        let i = self.scan_ws_comments_at(self.pos);
        if let Some((_, j)) = self.ident_at(i) {
            let k = self.scan_ws_comments_at(j);
            return self.chars.get(k) == Some(&'=')
                && !self.starts_at(k, "==");
        }
        false
    }

    // ---- program ----

    fn parse_program_inner(&mut self) -> Result<Program, Diagnostic> {
        let mut prog = Program {
            file: self.file.clone(),
            ..Default::default()
        };
        loop {
            self.skip_ws_comments();
            while self.peek() == Some(';') {
                self.pos += 1;
                self.skip_ws_comments();
            }
            if self.eof() {
                break;
            }
            let doc = if self.pending_doc.is_empty() {
                None
            } else {
                Some(self.pending_doc.join("\n"))
            };
            self.pending_doc.clear();
            if self.peek_keyword("import") {
                self.eat_keyword("import");
                let e = self.parse_string_expr()?;
                match e.kind {
                    ExprKind::Text(s) => prog.imports.push(s),
                    _ => {
                        return Err(self.err_at(
                            0,
                            "import path must be a plain string literal".to_string(),
                            Some("write the path as \"...\" without interpolation"),
                        ))
                    }
                }
            } else if self.peek_keyword("type") {
                prog.types.push(self.parse_type_decl(doc)?);
            } else if self.peek_keyword("fn") {
                prog.fns.push(self.parse_fn_decl(doc)?);
            } else {
                return Err(self.err_here(
                    "expected 'import', 'type', or 'fn' at the top level".to_string(),
                    Some("start each top-level item with import, type, or fn"),
                ));
            }
            self.pending_doc.clear();
        }
        Ok(prog)
    }

    fn parse_type_decl(&mut self, doc: Option<String>) -> Result<TypeDecl, Diagnostic> {
        let start = self.pos;
        self.eat_keyword("type");
        let (name, _) = self.read_ident("a type name")?;
        // '=' is optional: `type X { ... }` / `type X | A | B` are accepted,
        // canonical formatting always emits `type X = ...`.
        self.skip_ws_comments();
        if self.starts("==") {
            return Err(self.err_here(
                "expected '=' after the type name, found '=='".to_string(),
                Some("write a single '=' (or omit it) after the type name"),
            ));
        }
        let _ = self.eat_char('=');
        self.skip_ws_comments();
        let kind = if self.peek() == Some('{') {
            // record type
            self.pos += 1;
            let mut fields = Vec::new();
            loop {
                self.skip_ws_comments();
                if self.eof() {
                    return Err(self.err_here(
                        "unterminated record type: expected '}'".to_string(),
                        Some("add '}' to close the record type"),
                    ));
                }
                if self.peek() == Some('}') {
                    self.pos += 1;
                    break;
                }
                let (fname, _) = self.read_ident("a field name")?;
                self.expect_char(':', "after the field name")?;
                let ty = self.parse_type()?;
                fields.push((fname, ty));
                self.skip_ws_comments();
                if self.eat_char(',') {
                    continue;
                }
                if self.peek() == Some('}') {
                    self.pos += 1;
                    break;
                }
                // Fields may also be newline-separated without commas.
                if matches!(self.peek(), Some(c) if Self::is_ident_start(c)) {
                    continue;
                }
                return Err(self.err_here(
                    "expected ',' or '}' in record type".to_string(),
                    Some("separate fields with ',' or newlines and close with '}'"),
                ));
            }
            TypeKind::Record(fields)
        } else {
            // variant type
            let mut variants = Vec::new();
            let mut first = true;
            loop {
                self.skip_ws_comments();
                if self.eof() {
                    break;
                }
                if self.peek() == Some('|') {
                    self.pos += 1;
                    self.skip_ws_comments();
                } else if !first {
                    // next item ends this declaration
                    match self.current_word().as_deref() {
                        Some("fn") | Some("type") | Some("import") => break,
                        Some(_) => {}
                        None => break,
                    }
                }
                first = false;
                // a leading `|` was consumed above; if we are at a new item, stop
                match self.current_word().as_deref() {
                    Some("fn") | Some("type") | Some("import") => break,
                    _ => {}
                }
                if self.eof() {
                    break;
                }
                let vstart = self.pos;
                let (vname, _) = match self.peek() {
                    Some(c) if Self::is_ident_start(c) => self.read_ident_here(),
                    _ => break,
                };
                let mut vfields: Vec<VariantField> = Vec::new();
                self.skip_ws_comments();
                if self.peek() == Some('(') {
                    self.pos += 1;
                    loop {
                        self.skip_ws_comments();
                        if self.eof() {
                            return Err(self.err_here(
                                "unterminated variant fields: expected ')'".to_string(),
                                Some("add ')' to close the variant fields"),
                            ));
                        }
                        if self.peek() == Some(')') {
                            self.pos += 1;
                            break;
                        }
                        // named field?  ident ':'
                        let mut field_name: Option<String> = None;
                        if let Some((w, j)) = self.ident_at(self.pos) {
                            let k = self.scan_ws_comments_at(j);
                            if self.chars.get(k) == Some(&':')
                                && !self.starts_at(k, "::")
                            {
                                self.pos = k + 1;
                                field_name = Some(w);
                            }
                        }
                        let ty = self.parse_type()?;
                        vfields.push(VariantField {
                            name: field_name,
                            ty,
                        });
                        self.skip_ws_comments();
                        if self.eat_char(',') {
                            continue;
                        }
                        if self.peek() == Some(')') {
                            self.pos += 1;
                            break;
                        }
                        return Err(self.err_here(
                            "expected ',' or ')' in variant fields".to_string(),
                            Some("separate fields with ',' and close with ')'"),
                        ));
                    }
                }
                variants.push(VariantDecl {
                    name: vname,
                    fields: vfields,
                    span: self.span(vstart, self.pos),
                });
                self.skip_ws_comments();
                if self.peek() == Some('|') {
                    continue;
                }
                // loop top decides whether another variant follows
                match self.current_word().as_deref() {
                    Some("fn") | Some("type") | Some("import") => break,
                    Some(_) => continue,
                    None => break,
                }
            }
            TypeKind::Variant(variants)
        };
        Ok(TypeDecl {
            name,
            kind,
            span: self.span(start, self.pos),
            doc,
        })
    }

    fn parse_fn_decl(&mut self, doc: Option<String>) -> Result<FnDecl, Diagnostic> {
        let start = self.pos;
        self.eat_keyword("fn");
        let (name, _) = self.read_ident("a function name")?;
        let params = self.parse_params()?;
        let (ret, effects) = self.parse_ret_effects()?;
        self.skip_ws_comments();
        if self.peek() != Some('{') {
            return Err(self.err_here(
                format!("expected a body block '{{ ... }}' for fn '{}'", name),
                Some("add a { } block as the function body"),
            ));
        }
        let body = self.parse_block()?;
        Ok(FnDecl {
            name,
            params,
            ret,
            effects,
            body,
            span: self.span(start, self.pos),
            doc,
            file: self.file.clone(),
        })
    }

    fn parse_params(&mut self) -> Result<Vec<Param>, Diagnostic> {
        self.expect_char('(', "to start the parameter list")?;
        let mut params = Vec::new();
        loop {
            self.skip_ws_comments();
            if self.eof() {
                return Err(self.err_here(
                    "unterminated parameter list: expected ')'".to_string(),
                    Some("add ')' to close the parameter list"),
                ));
            }
            if self.peek() == Some(')') {
                self.pos += 1;
                break;
            }
            let (pname, pstart) = self.read_ident("a parameter name")?;
            self.skip_ws_comments();
            let ty = if self.peek() == Some(':') && !self.starts("::") {
                self.pos += 1;
                self.parse_type()?
            } else {
                TypeExpr::Unknown
            };
            params.push(Param {
                name: pname,
                ty,
                span: self.span(pstart, self.pos),
            });
            self.skip_ws_comments();
            if self.eat_char(',') {
                continue;
            }
            if self.peek() == Some(')') {
                self.pos += 1;
                break;
            }
            return Err(self.err_here(
                "expected ',' or ')' in parameter list".to_string(),
                Some("separate parameters with ','"),
            ));
        }
        Ok(params)
    }

    fn parse_ret_effects(&mut self) -> Result<(Option<TypeExpr>, Vec<String>), Diagnostic> {
        let mut ret = None;
        let mut effects: Vec<String> = Vec::new();
        loop {
            self.skip_ws_comments();
            if self.starts("->") {
                self.pos += 2;
                ret = Some(self.parse_type()?);
            } else if self.peek() == Some('!') && !self.starts("!=") {
                self.pos += 1;
                self.expect_char('{', "to start the effect list")?;
                loop {
                    self.skip_ws_comments();
                    if self.eof() {
                        return Err(self.err_here(
                            "unterminated effect list: expected '}'".to_string(),
                            Some("add '}' to close the effect list"),
                        ));
                    }
                    if self.peek() == Some('}') {
                        self.pos += 1;
                        break;
                    }
                    let (eff, _) = self.read_ident("an effect name")?;
                    if !effects.contains(&eff) {
                        effects.push(eff);
                    }
                    self.skip_ws_comments();
                    if self.eat_char(',') {
                        continue;
                    }
                    if self.peek() == Some('}') {
                        self.pos += 1;
                        break;
                    }
                    return Err(self.err_here(
                        "expected ',' or '}' in effect list".to_string(),
                        Some("separate effects with ',' inside !{ }"),
                    ));
                }
            } else {
                break;
            }
        }
        Ok((ret, effects))
    }

    // ---- types ----

    fn parse_type(&mut self) -> Result<TypeExpr, Diagnostic> {
        if self.depth > 180 {
            return Err(self.err_here(
                "type is nested too deeply".to_string(),
                Some("simplify the type expression"),
            ));
        }
        self.depth += 1;
        let r = self.parse_type_inner();
        self.depth -= 1;
        r
    }

    fn parse_type_inner(&mut self) -> Result<TypeExpr, Diagnostic> {
        self.skip_ws_comments();
        let start = self.pos;
        match self.peek() {
            Some('(') => {
                self.pos += 1;
                self.skip_ws_comments();
                if self.peek() == Some(')') {
                    self.pos += 1;
                    return Ok(TypeExpr::named("Unit"));
                }
                let inner = self.parse_type()?;
                self.skip_ws_comments();
                if self.peek() == Some(',') {
                    return Err(self.err_at(
                        start,
                        "tuple types are not supported".to_string(),
                        Some("use a record type, e.g. type P = { x: Int, y: Int }"),
                    ));
                }
                self.expect_char(')', "to close the parenthesized type")?;
                Ok(inner)
            }
            Some(c) if Self::is_ident_start(c) => {
                let (word, _) = self.read_ident_here();
                if word == "fn" {
                    self.expect_char('(', "to start the function type parameters")?;
                    let mut params = Vec::new();
                    loop {
                        self.skip_ws_comments();
                        if self.peek() == Some(')') {
                            self.pos += 1;
                            break;
                        }
                        params.push(self.parse_type()?);
                        self.skip_ws_comments();
                        if self.eat_char(',') {
                            continue;
                        }
                        if self.peek() == Some(')') {
                            self.pos += 1;
                            break;
                        }
                        return Err(self.err_here(
                            "expected ',' or ')' in function type".to_string(),
                            Some("write fn(A, B) -> C"),
                        ));
                    }
                    self.expect_str("->", "before the function return type")?;
                    let ret = self.parse_type()?;
                    Ok(TypeExpr::Fn(params, Box::new(ret)))
                } else {
                    self.skip_ws_comments();
                    let mut args = Vec::new();
                    if self.peek() == Some('<') {
                        self.pos += 1;
                        loop {
                            args.push(self.parse_type()?);
                            self.skip_ws_comments();
                            if self.eat_char(',') {
                                continue;
                            }
                            break;
                        }
                        self.expect_char('>', "to close the type arguments")?;
                    }
                    Ok(TypeExpr::Named(word, args))
                }
            }
            _ => Err(self.err_at(
                start,
                "expected a type".to_string(),
                Some("name a type like Int, Text, or List<Int>"),
            )),
        }
    }

    // ---- blocks & statements ----

    fn parse_block(&mut self) -> Result<Expr, Diagnostic> {
        let old = self.no_record;
        self.no_record = 0;
        let r = self.parse_block_inner();
        self.no_record = old;
        r
    }

    fn parse_block_inner(&mut self) -> Result<Expr, Diagnostic> {
        let start = self.pos;
        self.expect_char('{', "to start the block")?;
        let (stmts, tail) = self.parse_block_contents(true)?;
        self.expect_char('}', "to close the block")?;
        Ok(Expr::new(
            self.span(start, self.pos),
            ExprKind::Block(stmts, tail),
        ))
    }

    fn parse_block_contents(
        &mut self,
        until_brace: bool,
    ) -> Result<(Vec<Stmt>, Option<Box<Expr>>), Diagnostic> {
        let mut stmts: Vec<Stmt> = Vec::new();
        let mut tail: Option<Box<Expr>> = None;
        loop {
            self.skip_ws_comments();
            while self.peek() == Some(';') {
                self.pos += 1;
                self.pending_doc.clear();
                self.skip_ws_comments();
            }
            if self.eof() {
                if until_brace {
                    return Err(self.err_here(
                        "unterminated block: expected '}'".to_string(),
                        Some("add '}' to close the block"),
                    ));
                }
                break;
            }
            if until_brace && self.peek() == Some('}') {
                break;
            }
            self.pending_doc.clear();
            let stmt_start = self.pos;

            // let / var
            let word = self.current_word();
            if word.as_deref() == Some("let") || word.as_deref() == Some("var") {
                stmts.push(self.parse_let_stmt()?);
                continue;
            }

            // assignment: name '=' expr
            let is_kw = matches!(
                word.as_deref(),
                Some(
                    "fn" | "if" | "else" | "match" | "for" | "while" | "return" | "true"
                        | "false" | "in" | "type" | "import" | "let" | "var"
                )
            );
            if word.is_some() && !is_kw {
                let snap = self.snapshot();
                let (name, _) = self.read_ident_here();
                self.skip_ws_comments();
                if self.peek() == Some('=') && !self.starts("==") {
                    self.pos += 1;
                    let value = self.parse_expr_full()?;
                    stmts.push(Stmt {
                        span: self.span(stmt_start, self.pos),
                        kind: StmtKind::Assign { name, value },
                    });
                    continue;
                }
                self.restore(snap);
            }

            let expr = self.parse_expr_full()?;
            self.skip_ws_comments();
            if self.peek() == Some(';') {
                self.pos += 1;
                stmts.push(Stmt {
                    span: self.span(stmt_start, self.pos),
                    kind: StmtKind::Expr(expr),
                });
                continue;
            }
            let at_tail = if until_brace {
                self.peek() == Some('}')
            } else {
                self.eof()
            };
            if at_tail {
                tail = Some(Box::new(expr));
                break;
            }
            stmts.push(Stmt {
                span: self.span(stmt_start, self.pos),
                kind: StmtKind::Expr(expr),
            });
        }
        Ok((stmts, tail))
    }

    fn parse_let_stmt(&mut self) -> Result<Stmt, Diagnostic> {
        let start = self.pos;
        let (word, _) = self.read_ident("let or var")?;
        let mutable = word == "var";
        let (name, _) = self.read_ident("a variable name")?;
        self.skip_ws_comments();
        let ty = if self.peek() == Some(':') && !self.starts("::") {
            self.pos += 1;
            Some(self.parse_type()?)
        } else {
            None
        };
        self.skip_ws_comments();
        if self.starts("==") {
            return Err(self.err_here(
                "expected '=' in let binding, found '=='".to_string(),
                Some("use a single '=' to bind a value"),
            ));
        }
        self.expect_char('=', "after the let binding name")?;
        let value = self.parse_expr_full()?;
        Ok(Stmt {
            span: self.span(start, self.pos),
            kind: StmtKind::Let {
                name,
                mutable,
                ty,
                value,
            },
        })
    }

    // ---- expressions ----

    fn parse_expr_full(&mut self) -> Result<Expr, Diagnostic> {
        self.skip_ws_comments();
        if self.peek_keyword("return") {
            let start = self.pos;
            self.eat_keyword("return");
            self.skip_ws_comments();
            let inner = match self.peek() {
                None | Some('}') | Some(';') | Some(',') | Some(')') | Some(']') => {
                    Expr::new(self.span(start, self.pos), ExprKind::Block(vec![], None))
                }
                _ => self.parse_pipe()?,
            };
            let span = self.span(start, self.pos);
            return Ok(Expr::new(span, ExprKind::Return(Box::new(inner))));
        }
        self.parse_pipe()
    }

    fn parse_pipe(&mut self) -> Result<Expr, Diagnostic> {
        let mut left = self.parse_or()?;
        loop {
            self.skip_ws_comments();
            if !self.starts("|>") {
                break;
            }
            self.pos += 2;
            let right = self.parse_or()?;
            let span = left.span.merge(&right.span);
            left = Expr::new(
                span,
                ExprKind::Pipe {
                    left: Box::new(left),
                    right: Box::new(right),
                },
            );
        }
        Ok(left)
    }

    fn parse_or(&mut self) -> Result<Expr, Diagnostic> {
        let mut left = self.parse_and()?;
        loop {
            self.skip_ws_comments();
            if !self.starts("||") {
                break;
            }
            self.pos += 2;
            let right = self.parse_and()?;
            let span = left.span.merge(&right.span);
            left = Expr::new(
                span,
                ExprKind::Binary {
                    op: BinOp::Or,
                    left: Box::new(left),
                    right: Box::new(right),
                },
            );
        }
        Ok(left)
    }

    fn parse_and(&mut self) -> Result<Expr, Diagnostic> {
        let mut left = self.parse_eq()?;
        loop {
            self.skip_ws_comments();
            if !self.starts("&&") {
                break;
            }
            self.pos += 2;
            let right = self.parse_eq()?;
            let span = left.span.merge(&right.span);
            left = Expr::new(
                span,
                ExprKind::Binary {
                    op: BinOp::And,
                    left: Box::new(left),
                    right: Box::new(right),
                },
            );
        }
        Ok(left)
    }

    fn parse_eq(&mut self) -> Result<Expr, Diagnostic> {
        let mut left = self.parse_cmp()?;
        loop {
            self.skip_ws_comments();
            let op = if self.starts("==") {
                BinOp::Eq
            } else if self.starts("!=") {
                BinOp::Ne
            } else {
                break;
            };
            self.pos += 2;
            let right = self.parse_cmp()?;
            let span = left.span.merge(&right.span);
            left = Expr::new(
                span,
                ExprKind::Binary {
                    op,
                    left: Box::new(left),
                    right: Box::new(right),
                },
            );
        }
        Ok(left)
    }

    fn parse_cmp(&mut self) -> Result<Expr, Diagnostic> {
        let mut left = self.parse_range()?;
        loop {
            self.skip_ws_comments();
            let (op, n) = if self.starts("<=") {
                (BinOp::Le, 2)
            } else if self.starts(">=") {
                (BinOp::Ge, 2)
            } else if self.starts("<") {
                (BinOp::Lt, 1)
            } else if self.starts(">") {
                (BinOp::Gt, 1)
            } else {
                break;
            };
            self.pos += n;
            let right = self.parse_range()?;
            let span = left.span.merge(&right.span);
            left = Expr::new(
                span,
                ExprKind::Binary {
                    op,
                    left: Box::new(left),
                    right: Box::new(right),
                },
            );
        }
        Ok(left)
    }

    fn parse_range(&mut self) -> Result<Expr, Diagnostic> {
        let mut left = self.parse_add()?;
        loop {
            self.skip_ws_comments();
            if !self.starts("..") || self.starts("...") {
                break;
            }
            self.pos += 2;
            let right = self.parse_add()?;
            let span = left.span.merge(&right.span);
            left = Expr::new(
                span,
                ExprKind::Binary {
                    op: BinOp::Range,
                    left: Box::new(left),
                    right: Box::new(right),
                },
            );
        }
        Ok(left)
    }

    fn parse_add(&mut self) -> Result<Expr, Diagnostic> {
        let mut left = self.parse_mul()?;
        loop {
            self.skip_ws_comments();
            let op = match self.peek() {
                Some('+') => BinOp::Add,
                Some('-') if !self.starts("->") => BinOp::Sub,
                _ => break,
            };
            self.pos += 1;
            let right = self.parse_mul()?;
            let span = left.span.merge(&right.span);
            left = Expr::new(
                span,
                ExprKind::Binary {
                    op,
                    left: Box::new(left),
                    right: Box::new(right),
                },
            );
        }
        Ok(left)
    }

    fn parse_mul(&mut self) -> Result<Expr, Diagnostic> {
        let mut left = self.parse_unary()?;
        loop {
            self.skip_ws_comments();
            let op = match self.peek() {
                Some('*') => BinOp::Mul,
                Some('/') => BinOp::Div,
                Some('%') => BinOp::Mod,
                _ => break,
            };
            self.pos += 1;
            let right = self.parse_unary()?;
            let span = left.span.merge(&right.span);
            left = Expr::new(
                span,
                ExprKind::Binary {
                    op,
                    left: Box::new(left),
                    right: Box::new(right),
                },
            );
        }
        Ok(left)
    }

    fn parse_unary(&mut self) -> Result<Expr, Diagnostic> {
        self.skip_ws_comments();
        if self.peek() == Some('-') && !self.starts("->") {
            if self.depth > 180 {
                return Err(self.err_here(
                    "expression is nested too deeply".to_string(),
                    Some("remove some nested unary operators"),
                ));
            }
            let start = self.pos;
            self.pos += 1;
            self.depth += 1;
            let r = self.parse_unary();
            self.depth -= 1;
            let operand = r?;
            let span = self.span(start, self.pos);
            return Ok(Expr::new(
                span,
                ExprKind::Unary {
                    op: UnOp::Neg,
                    expr: Box::new(operand),
                },
            ));
        }
        if self.peek() == Some('!') && !self.starts("!=") {
            if self.depth > 180 {
                return Err(self.err_here(
                    "expression is nested too deeply".to_string(),
                    Some("remove some nested unary operators"),
                ));
            }
            let start = self.pos;
            self.pos += 1;
            self.depth += 1;
            let r = self.parse_unary();
            self.depth -= 1;
            let operand = r?;
            let span = self.span(start, self.pos);
            return Ok(Expr::new(
                span,
                ExprKind::Unary {
                    op: UnOp::Not,
                    expr: Box::new(operand),
                },
            ));
        }
        self.parse_postfix()
    }

    fn try_generic_types(&mut self) -> Option<Vec<TypeExpr>> {
        let snap = self.snapshot();
        self.pos += 1; // '<'
        let mut types = Vec::new();
        loop {
            match self.parse_type() {
                Ok(t) => types.push(t),
                Err(_) => {
                    self.restore(snap);
                    return None;
                }
            }
            self.skip_ws_comments();
            if self.peek() == Some(',') {
                self.pos += 1;
                continue;
            }
            break;
        }
        self.skip_ws_comments();
        if self.peek() != Some('>') {
            self.restore(snap);
            return None;
        }
        self.pos += 1;
        self.skip_ws_comments();
        if self.peek() != Some('(') {
            self.restore(snap);
            return None;
        }
        Some(types)
    }

    fn parse_postfix(&mut self) -> Result<Expr, Diagnostic> {
        let mut e = self.parse_atom()?;
        loop {
            self.skip_ws_comments();
            if self.peek() == Some('<') {
                if let Some(types) = self.try_generic_types() {
                    let args = self.parse_call_args()?;
                    let span = e.span.merge(&self.span(self.pos, self.pos));
                    e = Expr::new(
                        span,
                        ExprKind::Call {
                            func: Box::new(e),
                            args,
                            type_args: types,
                        },
                    );
                    continue;
                }
            }
            if self.peek() == Some('(') {
                let args = self.parse_call_args()?;
                let span = e.span.merge(&self.span(self.pos, self.pos));
                e = Expr::new(
                    span,
                    ExprKind::Call {
                        func: Box::new(e),
                        args,
                        type_args: vec![],
                    },
                );
                continue;
            }
            if self.peek() == Some('[') {
                self.pos += 1;
                let old = self.no_record;
                self.no_record = 0;
                let r = self.parse_expr_full();
                self.no_record = old;
                let idx = r?;
                let span = e.span.merge(&self.span(self.pos, self.pos));
                self.expect_char(']', "to close the index")?;
                e = Expr::new(
                    span,
                    ExprKind::Index {
                        obj: Box::new(e),
                        index: Box::new(idx),
                    },
                );
                continue;
            }
            if self.peek() == Some('.')
                && !self.starts("..")
                && matches!(self.peek_at(1), Some(c) if Self::is_ident_start(c))
            {
                self.pos += 1;
                let (name, _) = self.read_ident("a field name")?;
                let span = e.span.merge(&self.span(self.pos, self.pos));
                e = Expr::new(
                    span,
                    ExprKind::Field {
                        obj: Box::new(e),
                        name,
                    },
                );
                continue;
            }
            if self.peek() == Some('?') {
                self.pos += 1;
                let span = e.span.merge(&self.span(self.pos, self.pos));
                e = Expr::new(span, ExprKind::Try(Box::new(e)));
                continue;
            }
            break;
        }
        Ok(e)
    }

    fn parse_call_args(&mut self) -> Result<Vec<CallArg>, Diagnostic> {
        let old = self.no_record;
        self.no_record = 0;
        let r = self.parse_call_args_inner();
        self.no_record = old;
        r
    }

    fn parse_call_args_inner(&mut self) -> Result<Vec<CallArg>, Diagnostic> {
        self.expect_char('(', "to start the arguments")?;
        let mut args = Vec::new();
        loop {
            self.skip_ws_comments();
            if self.eof() {
                return Err(self.err_here(
                    "unterminated call arguments: expected ')'".to_string(),
                    Some("add ')' to close the call"),
                ));
            }
            if self.peek() == Some(')') {
                self.pos += 1;
                break;
            }
            // named argument? ident ':'
            let mut arg_name: Option<String> = None;
            if let Some((w, j)) = self.ident_at(self.pos) {
                let k = self.scan_ws_comments_at(j);
                if self.chars.get(k) == Some(&':') && !self.starts_at(k, "::") {
                    self.pos = k + 1;
                    arg_name = Some(w);
                }
            }
            let value = self.parse_expr_full()?;
            args.push(CallArg {
                name: arg_name,
                value,
            });
            self.skip_ws_comments();
            if self.eat_char(',') {
                continue;
            }
            if self.peek() == Some(')') {
                self.pos += 1;
                break;
            }
            return Err(self.err_here(
                "expected ',' or ')' in call arguments".to_string(),
                Some("separate arguments with ',' and close with ')'"),
            ));
        }
        Ok(args)
    }

    // ---- atoms ----

    fn parse_atom(&mut self) -> Result<Expr, Diagnostic> {
        if self.depth > 180 {
            return Err(self.err_here(
                "expression is nested too deeply".to_string(),
                Some("split the expression into named steps with let"),
            ));
        }
        self.depth += 1;
        let r = self.parse_atom_inner();
        self.depth -= 1;
        r
    }

    fn parse_atom_inner(&mut self) -> Result<Expr, Diagnostic> {
        self.skip_ws_comments();
        let start = self.pos;
        let c = match self.peek() {
            Some(c) => c,
            None => {
                return Err(self.err_at(
                    start,
                    "expected an expression".to_string(),
                    Some("write a value, a name, or '(' expression ')'"),
                ))
            }
        };
        match c {
            '"' => self.parse_string_expr(),
            '0'..='9' => {
                let n = self.parse_number_literal()?;
                Ok(self.num_expr(n, start))
            }
            '.' if matches!(self.peek_at(1), Some(d) if d.is_ascii_digit()) => {
                let n = self.parse_number_literal()?;
                Ok(self.num_expr(n, start))
            }
            '(' => {
                self.pos += 1;
                let old = self.no_record;
                self.no_record = 0;
                let r: Result<Expr, Diagnostic> = (|| {
                    self.skip_ws_comments();
                    if self.peek() == Some(')') {
                        self.pos += 1;
                        return Ok(Expr::new(
                            self.span(start, self.pos),
                            ExprKind::Block(vec![], None),
                        ));
                    }
                    let e = self.parse_expr_full()?;
                    self.expect_char(')', "to close the parenthesized expression")?;
                    Ok(e)
                })();
                self.no_record = old;
                r
            }
            '[' => {
                self.pos += 1;
                let old = self.no_record;
                self.no_record = 0;
                let r: Result<Expr, Diagnostic> = (|| {
                    let mut elems = Vec::new();
                    loop {
                        self.skip_ws_comments();
                        if self.eof() {
                            return Err(self.err_here(
                                "unterminated list: expected ']'".to_string(),
                                Some("add ']' to close the list"),
                            ));
                        }
                        if self.peek() == Some(']') {
                            self.pos += 1;
                            break;
                        }
                        elems.push(self.parse_expr_full()?);
                        self.skip_ws_comments();
                        if self.eat_char(',') {
                            continue;
                        }
                        if self.peek() == Some(']') {
                            self.pos += 1;
                            break;
                        }
                        return Err(self.err_here(
                            "expected ',' or ']' in list".to_string(),
                            Some("separate elements with ',' and close with ']'"),
                        ));
                    }
                    Ok(Expr::new(
                        self.span(start, self.pos),
                        ExprKind::List(elems),
                    ))
                })();
                self.no_record = old;
                r
            }
            '{' => self.parse_brace_atom(start),
            c if Self::is_ident_start(c) => {
                let (word, _) = self.read_ident_here();
                match word.as_str() {
                    "true" => Ok(Expr::new(
                        self.span(start, self.pos),
                        ExprKind::Bool(true),
                    )),
                    "false" => Ok(Expr::new(
                        self.span(start, self.pos),
                        ExprKind::Bool(false),
                    )),
                    "fn" => self.parse_lambda_rest(start),
                    "if" => self.parse_if_rest(start),
                    "match" => self.parse_match_rest(start),
                    "for" => self.parse_for_rest(start),
                    "while" => self.parse_while_rest(start),
                    "return" => {
                        self.skip_ws_comments();
                        let inner = match self.peek() {
                            None | Some('}') | Some(';') | Some(',') | Some(')') | Some(']') => {
                                Expr::new(
                                    self.span(start, self.pos),
                                    ExprKind::Block(vec![], None),
                                )
                            }
                            _ => self.parse_pipe()?,
                        };
                        let span = self.span(start, self.pos);
                        Ok(Expr::new(span, ExprKind::Return(Box::new(inner))))
                    }
                    "let" | "var" | "else" | "in" | "type" | "import" => {
                        Err(self.err_at(
                            start,
                            format!("expected an expression, found keyword '{}'", word),
                            Some("write a value or name here"),
                        ))
                    }
                    _ => {
                        if self.no_record == 0 {
                            let after_ident = self.pos;
                            let saved_doc = self.pending_doc.clone();
                            self.skip_ws_comments();
                            if self.peek() == Some('{') {
                                let brace = self.pos;
                                if self.recordish_at_brace(brace) {
                                    self.pos += 1;
                                    return self.parse_record_rest(start, Some(word));
                                }
                            }
                            self.pos = after_ident;
                            self.pending_doc = saved_doc;
                        }
                        Ok(Expr::new(
                            self.span(start, self.pos),
                            ExprKind::Var(word),
                        ))
                    }
                }
            }
            _ => Err(self.err_at(
                start,
                format!("expected an expression, found '{}'", c),
                Some("write a value, a name, or '(' expression ')'"),
            )),
        }
    }

    fn num_expr(&self, n: NumLit, start: usize) -> Expr {
        let span = self.span(start, self.pos);
        match n {
            NumLit::Int(i) => Expr::new(span, ExprKind::Int(i)),
            NumLit::Float(f) => Expr::new(span, ExprKind::Float(f)),
        }
    }

    fn parse_number_literal(&mut self) -> Result<NumLit, Diagnostic> {
        let start = self.pos;
        // leading '.' float: .5
        if self.peek() == Some('.') {
            self.pos += 1;
            let mut digits = String::new();
            while matches!(self.peek(), Some(c) if c.is_ascii_digit() || c == '_') {
                if self.peek() != Some('_') {
                    digits.push(self.peek().unwrap_or('0'));
                }
                self.pos += 1;
            }
            let text = format!("0.{}", digits);
            return match text.parse::<f64>() {
                Ok(f) => Ok(NumLit::Float(f)),
                Err(_) => Err(self.err_at(
                    start,
                    "invalid number literal".to_string(),
                    Some("write digits, e.g. 3.14"),
                )),
            };
        }
        // hex
        if self.starts("0x") || self.starts("0X") {
            self.pos += 2;
            let mut digits = String::new();
            while matches!(self.peek(), Some(c) if c.is_ascii_hexdigit() || c == '_') {
                if self.peek() != Some('_') {
                    digits.push(self.peek().unwrap_or('0'));
                }
                self.pos += 1;
            }
            if matches!(self.peek(), Some(c) if Self::is_ident_start(c)) {
                return Err(self.err_at(
                    start,
                    "invalid number literal".to_string(),
                    Some("remove trailing letters from the number"),
                ));
            }
            return match i64::from_str_radix(&digits, 16) {
                Ok(i) => Ok(NumLit::Int(i)),
                Err(_) => Err(self.err_at(
                    start,
                    "integer literal out of range".to_string(),
                    Some("use a smaller integer literal"),
                )),
            };
        }
        let mut text = String::new();
        while matches!(self.peek(), Some(c) if c.is_ascii_digit() || c == '_') {
            if self.peek() != Some('_') {
                text.push(self.peek().unwrap_or('0'));
            }
            self.pos += 1;
        }
        let mut is_float = false;
        if self.peek() == Some('.')
            && matches!(self.peek_at(1), Some(d) if d.is_ascii_digit())
        {
            is_float = true;
            text.push('.');
            self.pos += 1;
            while matches!(self.peek(), Some(c) if c.is_ascii_digit() || c == '_') {
                if self.peek() != Some('_') {
                    text.push(self.peek().unwrap_or('0'));
                }
                self.pos += 1;
            }
        }
        if matches!(self.peek(), Some('e') | Some('E')) {
            let mut look = 1usize;
            if matches!(self.peek_at(look), Some('+') | Some('-')) {
                look += 1;
            }
            if matches!(self.peek_at(look), Some(d) if d.is_ascii_digit()) {
                is_float = true;
                text.push(self.peek().unwrap_or('e'));
                self.pos += 1;
                if matches!(self.peek(), Some('+') | Some('-')) {
                    text.push(self.peek().unwrap_or('+'));
                    self.pos += 1;
                }
                while matches!(self.peek(), Some(c) if c.is_ascii_digit() || c == '_') {
                    if self.peek() != Some('_') {
                        text.push(self.peek().unwrap_or('0'));
                    }
                    self.pos += 1;
                }
            }
        }
        if matches!(self.peek(), Some(c) if Self::is_ident_start(c)) {
            return Err(self.err_at(
                start,
                "invalid number literal".to_string(),
                Some("remove trailing letters from the number"),
            ));
        }
        if is_float {
            match text.parse::<f64>() {
                Ok(f) => Ok(NumLit::Float(f)),
                Err(_) => Err(self.err_at(
                    start,
                    "invalid number literal".to_string(),
                    Some("write digits, e.g. 3.14"),
                )),
            }
        } else {
            match text.parse::<i64>() {
                Ok(i) => Ok(NumLit::Int(i)),
                Err(_) => Err(self.err_at(
                    start,
                    "integer literal out of range".to_string(),
                    Some("use a smaller integer literal"),
                )),
            }
        }
    }

    /// Find the index of the `}` matching the `{` at `brace`, respecting
    /// nested braces, nested strings (with their own interpolations), and
    /// backslash escapes. Returns None if unterminated.
    fn find_interp_close(&self, brace: usize) -> Option<usize> {
        let mut depth = 1usize;
        let mut i = brace + 1;
        while i < self.chars.len() {
            let c = self.chars[i];
            if c == '\\' {
                i += 2;
                continue;
            }
            if c == '"' {
                i = self.skip_string_at(i)?;
                continue;
            }
            if c == '{' {
                depth += 1;
            } else if c == '}' {
                depth -= 1;
                if depth == 0 {
                    return Some(i);
                }
            }
            i += 1;
        }
        None
    }

    /// Starting at a `"` (index `start`), return the index just past the
    /// closing quote, handling escapes and nested interpolations.
    fn skip_string_at(&self, start: usize) -> Option<usize> {
        let mut i = start + 1;
        while i < self.chars.len() {
            let c = self.chars[i];
            if c == '\\' {
                i += 2;
                continue;
            }
            if c == '"' {
                return Some(i + 1);
            }
            if c == '{' {
                i = self.find_interp_close(i).map(|close| close + 1)?;
                continue;
            }
            if c == '$' && self.chars.get(i + 1) == Some(&'{') {
                i = self.find_interp_close(i + 1).map(|close| close + 1)?;
                continue;
            }
            i += 1;
        }
        None
    }

    /// Decode a literal string segment (chars[from..to]) applying string
    /// escape rules. Used for brace groups that are not valid expressions
    /// (e.g. embedded JSON text).
    fn decode_literal_segment(&self, from: usize, to: usize) -> String {
        let mut out = String::new();
        let mut i = from;
        while i < to && i < self.chars.len() {
            let c = self.chars[i];
            if c == '\\' && i + 1 < to && i + 1 < self.chars.len() {
                let e = self.chars[i + 1];
                i += 2;
                match e {
                    'n' => out.push('\n'),
                    't' => out.push('\t'),
                    'r' => out.push('\r'),
                    '\\' => out.push('\\'),
                    '"' => out.push('"'),
                    '\'' => out.push('\''),
                    '/' => out.push('/'),
                    'u' => {
                        let mut hex = String::new();
                        let mut ok = i + 4 <= to;
                        if ok {
                            for k in 0..4 {
                                let h = self.chars[i + k];
                                if h.is_ascii_hexdigit() {
                                    hex.push(h);
                                } else {
                                    ok = false;
                                    break;
                                }
                            }
                        }
                        if ok {
                            let n = u32::from_str_radix(&hex, 16).unwrap_or(0xfffd);
                            out.push(char::from_u32(n).unwrap_or('\u{fffd}'));
                            i += 4;
                        } else {
                            out.push('u');
                        }
                    }
                    other => {
                        out.push('\\');
                        out.push(other);
                    }
                }
            } else {
                out.push(c);
                i += 1;
            }
        }
        out
    }

    /// Handle a `{...}` or `${...}` candidate group inside a string at the
    /// current position. If the content parses as a complete expression it
    /// becomes an interpolation part; otherwise the whole group (including
    /// braces and any `$`) is literal text.
    fn handle_interp_candidate(
        &mut self,
        lit: &mut String,
        parts: &mut Vec<InterpPart>,
        interpolated: &mut bool,
    ) -> Result<(), Diagnostic> {
        let cand_start = self.pos;
        let brace = if self.peek() == Some('$') {
            self.pos + 1
        } else {
            self.pos
        };
        let close = match self.find_interp_close(brace) {
            Some(c) => c,
            None => {
                return Err(self.err_at(
                    brace,
                    "unterminated string interpolation: expected '}'".to_string(),
                    Some("add '}' to close the interpolation in the string"),
                ))
            }
        };
        // Try parsing brace+1..close as a complete expression.
        let saved_pos = self.pos;
        let saved_doc = self.pending_doc.clone();
        let saved_no_record = self.no_record;
        let saved_depth = self.depth;
        self.pos = brace + 1;
        let old_nr = self.no_record;
        self.no_record = 0;
        let attempt = self.parse_expr_full();
        self.no_record = old_nr;
        let parsed: Option<Expr> = match attempt {
            Ok(e) => {
                self.skip_ws_comments();
                if self.pos == close {
                    Some(e)
                } else {
                    None
                }
            }
            Err(_) => None,
        };
        // Restore parser state regardless of outcome.
        self.pos = saved_pos;
        self.pending_doc = saved_doc;
        self.no_record = saved_no_record;
        self.depth = saved_depth;
        match parsed {
            Some(expr) => {
                if !lit.is_empty() {
                    parts.push(InterpPart::Lit(std::mem::take(lit)));
                }
                parts.push(InterpPart::Expr(Box::new(expr)));
                *interpolated = true;
                self.pos = close + 1;
            }
            None => {
                let decoded = self.decode_literal_segment(cand_start, close + 1);
                lit.push_str(&decoded);
                self.pos = close + 1;
            }
        }
        Ok(())
    }

    fn parse_string_expr(&mut self) -> Result<Expr, Diagnostic> {
        self.skip_ws_comments();
        let start = self.pos;
        // assume peek == '"'
        self.pos += 1;
        let mut lit = String::new();
        let mut parts: Vec<InterpPart> = Vec::new();
        let mut interpolated = false;
        loop {
            let c = match self.peek() {
                Some(c) => c,
                None => {
                    return Err(self.err_at(
                        start,
                        "unterminated string literal".to_string(),
                        Some("add a closing \" to the string"),
                    ))
                }
            };
            match c {
                '"' => {
                    self.pos += 1;
                    break;
                }
                '\\' => {
                    self.pos += 1;
                    let e = match self.peek() {
                        Some(e) => e,
                        None => {
                            return Err(self.err_at(
                                start,
                                "unterminated string literal".to_string(),
                                Some("add a closing \" to the string"),
                            ))
                        }
                    };
                    self.pos += 1;
                    match e {
                        'n' => lit.push('\n'),
                        't' => lit.push('\t'),
                        'r' => lit.push('\r'),
                        '\\' => lit.push('\\'),
                        '"' => lit.push('"'),
                        '\'' => lit.push('\''),
                        '/' => lit.push('/'),
                        'u' => {
                            let mut hex = String::new();
                            let mut ok = true;
                            for _ in 0..4 {
                                match self.peek() {
                                    Some(h) if h.is_ascii_hexdigit() => {
                                        hex.push(h);
                                        self.pos += 1;
                                    }
                                    _ => {
                                        ok = false;
                                        break;
                                    }
                                }
                            }
                            if !ok {
                                return Err(self.err_at(
                                    start,
                                    "invalid \\u escape in string".to_string(),
                                    Some("write \\u followed by 4 hex digits, or use \\n, \\t, \\\""),
                                ));
                            }
                            let n = u32::from_str_radix(&hex, 16).unwrap_or(0xfffd);
                            lit.push(char::from_u32(n).unwrap_or('\u{fffd}'));
                        }
                        other => {
                            lit.push('\\');
                            lit.push(other);
                        }
                    }
                }
                '{' => {
                    self.handle_interp_candidate(&mut lit, &mut parts, &mut interpolated)?;
                }
                '$' if self.peek_at(1) == Some('{') => {
                    self.handle_interp_candidate(&mut lit, &mut parts, &mut interpolated)?;
                }
                _ => {
                    lit.push(c);
                    self.pos += 1;
                }
            }
        }
        let span = self.span(start, self.pos);
        if !interpolated {
            Ok(Expr::new(span, ExprKind::Text(lit)))
        } else {
            if !lit.is_empty() {
                parts.push(InterpPart::Lit(lit));
            }
            Ok(Expr::new(span, ExprKind::Interpolated(parts)))
        }
    }

    fn recordish_at_brace(&self, brace: usize) -> bool {
        let i = self.scan_ws_comments_at(brace + 1);
        if self.starts_at(i, "...") {
            return true;
        }
        if let Some((_, j)) = self.ident_at(i) {
            let k = self.scan_ws_comments_at(j);
            return self.chars.get(k) == Some(&':') && !self.starts_at(k, "::");
        }
        false
    }

    fn parse_brace_atom(&mut self, start: usize) -> Result<Expr, Diagnostic> {
        // pos at '{'
        let after = self.scan_ws_comments_at(self.pos + 1);
        if self.starts_at(after, "...") {
            self.pos += 1;
            return self.parse_record_rest(start, None);
        }
        if self.chars.get(after) == Some(&'}') {
            self.pos = after + 1;
            return Ok(Expr::new(
                self.span(start, self.pos),
                ExprKind::MapLit(vec![]),
            ));
        }
        if let Some((w, j)) = self.ident_at(after) {
            if matches!(w.as_str(), "let" | "var" | "return" | "for" | "while") {
                return self.parse_block();
            }
            let k = self.scan_ws_comments_at(j);
            if self.chars.get(k) == Some(&':') && !self.starts_at(k, "::") {
                self.pos += 1;
                return self.parse_record_rest(start, None);
            }
            if self.chars.get(k) == Some(&'=') && !self.starts_at(k, "==") {
                return self.parse_block();
            }
        }
        // speculative: map literal (key ':') vs block
        let snap = self.snapshot();
        self.pos += 1;
        let old = self.no_record;
        self.no_record = 0;
        let attempt = self.parse_expr_full();
        self.no_record = old;
        match attempt {
            Ok(_) => {
                self.skip_ws_comments();
                if self.peek() == Some(':') {
                    self.restore(snap);
                    self.parse_maplit(start)
                } else {
                    self.restore(snap);
                    self.parse_block()
                }
            }
            Err(_) => {
                self.restore(snap);
                self.parse_block()
            }
        }
    }

    fn parse_maplit(&mut self, start: usize) -> Result<Expr, Diagnostic> {
        let old = self.no_record;
        self.no_record = 0;
        let r = self.parse_maplit_inner(start);
        self.no_record = old;
        r
    }

    fn parse_maplit_inner(&mut self, start: usize) -> Result<Expr, Diagnostic> {
        self.expect_char('{', "to start the map literal")?;
        let mut entries = Vec::new();
        loop {
            self.skip_ws_comments();
            if self.eof() {
                return Err(self.err_here(
                    "unterminated map literal: expected '}'".to_string(),
                    Some("add '}' to close the map"),
                ));
            }
            if self.peek() == Some('}') {
                self.pos += 1;
                break;
            }
            let k = self.parse_expr_full()?;
            self.expect_char(':', "between map key and value")?;
            let v = self.parse_expr_full()?;
            entries.push((k, v));
            self.skip_ws_comments();
            if self.eat_char(',') {
                continue;
            }
            if self.peek() == Some('}') {
                self.pos += 1;
                break;
            }
            return Err(self.err_here(
                "expected ',' or '}' in map literal".to_string(),
                Some("separate entries with ',' and close with '}'"),
            ));
        }
        Ok(Expr::new(
            self.span(start, self.pos),
            ExprKind::MapLit(entries),
        ))
    }

    fn parse_record_rest(
        &mut self,
        start: usize,
        ty: Option<String>,
    ) -> Result<Expr, Diagnostic> {
        let old = self.no_record;
        self.no_record = 0;
        let r = self.parse_record_rest_inner(start, ty);
        self.no_record = old;
        r
    }

    fn parse_record_rest_inner(
        &mut self,
        start: usize,
        ty: Option<String>,
    ) -> Result<Expr, Diagnostic> {
        // '{' already consumed
        let mut fields: Vec<(String, Expr)> = Vec::new();
        let mut spread: Option<Box<Expr>> = None;
        loop {
            self.skip_ws_comments();
            if self.eof() {
                return Err(self.err_here(
                    "unterminated record literal: expected '}'".to_string(),
                    Some("add '}' to close the record"),
                ));
            }
            if self.peek() == Some('}') {
                self.pos += 1;
                break;
            }
            if self.starts("...") {
                if spread.is_some() {
                    return Err(self.err_here(
                        "record literal has multiple spreads".to_string(),
                        Some("use a single '...' spread in a record literal"),
                    ));
                }
                self.pos += 3;
                spread = Some(Box::new(self.parse_expr_full()?));
            } else {
                let (fname, _) = self.read_ident("a field name")?;
                self.expect_char(':', "after the field name")?;
                let v = self.parse_expr_full()?;
                fields.push((fname, v));
            }
            self.skip_ws_comments();
            if self.eat_char(',') {
                continue;
            }
            if self.peek() == Some('}') {
                self.pos += 1;
                break;
            }
            return Err(self.err_here(
                "expected ',' or '}' in record literal".to_string(),
                Some("separate fields with ',' and close with '}'"),
            ));
        }
        Ok(Expr::new(
            self.span(start, self.pos),
            ExprKind::RecordLit { ty, fields, spread },
        ))
    }

    fn parse_block_or_expr(&mut self) -> Result<Expr, Diagnostic> {
        self.skip_ws_comments();
        if self.peek() == Some('{') {
            self.parse_block()
        } else {
            self.parse_expr_full()
        }
    }

    fn parse_if_rest(&mut self, start: usize) -> Result<Expr, Diagnostic> {
        self.no_record += 1;
        let cres = self.parse_expr_full();
        self.no_record -= 1;
        let cond = cres?;
        let then_e = self.parse_block_or_expr()?;
        self.skip_ws_comments();
        let else_ = if self.peek_keyword("else") {
            self.eat_keyword("else");
            self.skip_ws_comments();
            if self.peek_keyword("if") {
                let istart = self.pos;
                self.eat_keyword("if");
                Some(Box::new(self.parse_if_rest(istart)?))
            } else if self.peek() == Some('{') {
                Some(Box::new(self.parse_block()?))
            } else {
                Some(Box::new(self.parse_expr_full()?))
            }
        } else {
            None
        };
        let span = self.span(start, self.pos);
        Ok(Expr::new(
            span,
            ExprKind::If {
                cond: Box::new(cond),
                then: Box::new(then_e),
                else_,
            },
        ))
    }

    fn parse_match_rest(&mut self, start: usize) -> Result<Expr, Diagnostic> {
        self.no_record += 1;
        let sres = self.parse_expr_full();
        self.no_record -= 1;
        let scrut = sres?;
        self.expect_char('{', "to start the match arms")?;
        let old = self.no_record;
        self.no_record = 0;
        let r = self.parse_match_arms(start, scrut);
        self.no_record = old;
        r
    }

    fn parse_match_arms(&mut self, start: usize, scrut: Expr) -> Result<Expr, Diagnostic> {
        let mut arms = Vec::new();
        loop {
            self.skip_ws_comments();
            if self.eof() {
                return Err(self.err_here(
                    "unterminated match: expected '}'".to_string(),
                    Some("add '}' to close the match"),
                ));
            }
            if self.peek() == Some('}') {
                self.pos += 1;
                break;
            }
            let astart = self.pos;
            let pattern = self.parse_pattern()?;
            self.expect_str("=>", "after the match pattern")?;
            let body = self.parse_expr_full()?;
            let span = self.span(astart, self.pos);
            arms.push(MatchArm {
                pattern,
                body,
                span,
            });
            self.skip_ws_comments();
            if self.peek() == Some(',') {
                self.pos += 1;
            }
        }
        let span = self.span(start, self.pos);
        Ok(Expr::new(
            span,
            ExprKind::Match { scrut: Box::new(scrut), arms },
        ))
    }

    fn parse_for_rest(&mut self, start: usize) -> Result<Expr, Diagnostic> {
        let (var, _) = self.read_ident("the loop variable name")?;
        self.skip_ws_comments();
        if !self.eat_keyword("in") {
            return Err(self.err_here(
                "expected 'in' after the for loop variable".to_string(),
                Some("write: for x in xs { ... }"),
            ));
        }
        self.no_record += 1;
        let ires = self.parse_expr_full();
        self.no_record -= 1;
        let iter = ires?;
        let body = self.parse_block_or_expr()?;
        let span = self.span(start, self.pos);
        Ok(Expr::new(
            span,
            ExprKind::For {
                var,
                iter: Box::new(iter),
                body: Box::new(body),
            },
        ))
    }

    fn parse_while_rest(&mut self, start: usize) -> Result<Expr, Diagnostic> {
        self.no_record += 1;
        let cres = self.parse_expr_full();
        self.no_record -= 1;
        let cond = cres?;
        let body = self.parse_block_or_expr()?;
        let span = self.span(start, self.pos);
        Ok(Expr::new(
            span,
            ExprKind::While {
                cond: Box::new(cond),
                body: Box::new(body),
            },
        ))
    }

    fn parse_lambda_rest(&mut self, start: usize) -> Result<Expr, Diagnostic> {
        let params = self.parse_params()?;
        let (ret, effects) = self.parse_ret_effects()?;
        let _ = ret; // Lambda carries no return type field; type is inferred.
        // NOTE: a lambda return annotation is syntax-checked by parse_ret_effects
        // but validated again by the checker via the body? AST has no slot, so
        // we encode nothing. (Lambda ret annotations are advisory.)
        let body = self.parse_block_or_expr()?;
        let span = self.span(start, self.pos);
        Ok(Expr::new(
            span,
            ExprKind::Lambda {
                params,
                body: Box::new(body),
                effects,
            },
        ))
    }

    // ---- patterns ----

    fn parse_pattern(&mut self) -> Result<Pattern, Diagnostic> {
        if self.depth > 180 {
            return Err(self.err_here(
                "pattern is nested too deeply".to_string(),
                Some("simplify the pattern"),
            ));
        }
        self.depth += 1;
        let r = self.parse_pattern_inner();
        self.depth -= 1;
        r
    }

    fn parse_pattern_inner(&mut self) -> Result<Pattern, Diagnostic> {
        self.skip_ws_comments();
        let start = self.pos;
        if self.starts("..") {
            self.pos += 2;
            return Ok(Pattern::Wildcard);
        }
        match self.peek() {
            Some('-') => {
                self.pos += 1;
                self.skip_ws_comments();
                let n = self.parse_number_literal()?;
                Ok(match n {
                    NumLit::Int(i) => Pattern::Int(-i),
                    NumLit::Float(f) => Pattern::Float(-f),
                })
            }
            Some(c) if c.is_ascii_digit() => {
                let n = self.parse_number_literal()?;
                Ok(match n {
                    NumLit::Int(i) => Pattern::Int(i),
                    NumLit::Float(f) => Pattern::Float(f),
                })
            }
            Some('.') if matches!(self.peek_at(1), Some(d) if d.is_ascii_digit()) => {
                let n = self.parse_number_literal()?;
                Ok(match n {
                    NumLit::Int(i) => Pattern::Int(i),
                    NumLit::Float(f) => Pattern::Float(f),
                })
            }
            Some('"') => {
                let e = self.parse_string_expr()?;
                match e.kind {
                    ExprKind::Text(s) => Ok(Pattern::Text(s)),
                    _ => Err(self.err_at(
                        start,
                        "string pattern must be a plain literal".to_string(),
                        Some("remove the { } interpolation from the pattern"),
                    )),
                }
            }
            Some('[') => {
                self.pos += 1;
                let mut pats = Vec::new();
                loop {
                    self.skip_ws_comments();
                    if self.eof() {
                        return Err(self.err_here(
                            "unterminated list pattern: expected ']'".to_string(),
                            Some("add ']' to close the pattern"),
                        ));
                    }
                    if self.peek() == Some(']') {
                        self.pos += 1;
                        break;
                    }
                    pats.push(self.parse_pattern()?);
                    self.skip_ws_comments();
                    if self.eat_char(',') {
                        continue;
                    }
                    if self.peek() == Some(']') {
                        self.pos += 1;
                        break;
                    }
                    return Err(self.err_here(
                        "expected ',' or ']' in list pattern".to_string(),
                        Some("separate sub-patterns with ','"),
                    ));
                }
                Ok(Pattern::List(pats))
            }
            Some('(') => {
                self.pos += 1;
                let p = self.parse_pattern()?;
                self.expect_char(')', "to close the pattern")?;
                Ok(p)
            }
            Some(c) if Self::is_ident_start(c) => {
                let (word, _) = self.read_ident_here();
                match word.as_str() {
                    "true" => Ok(Pattern::Bool(true)),
                    "false" => Ok(Pattern::Bool(false)),
                    "_" => Ok(Pattern::Wildcard),
                    _ if word.chars().next().map(|c| c.is_uppercase()).unwrap_or(false) => {
                        let mut args = Vec::new();
                        self.skip_ws_comments();
                        if self.peek() == Some('(') {
                            self.pos += 1;
                            loop {
                                self.skip_ws_comments();
                                if self.eof() {
                                    return Err(self.err_here(
                                        "unterminated variant pattern: expected ')'"
                                            .to_string(),
                                        Some("add ')' to close the pattern"),
                                    ));
                                }
                                if self.peek() == Some(')') {
                                    self.pos += 1;
                                    break;
                                }
                                // named sub-pattern? ident ':' pattern (name dropped)
                                if let Some((w, j)) = self.ident_at(self.pos) {
                                    let k = self.scan_ws_comments_at(j);
                                    if self.chars.get(k) == Some(&':')
                                        && !self.starts_at(k, "::")
                                        && w != "_"
                                    {
                                        self.pos = k + 1;
                                    }
                                }
                                args.push(self.parse_pattern()?);
                                self.skip_ws_comments();
                                if self.eat_char(',') {
                                    continue;
                                }
                                if self.peek() == Some(')') {
                                    self.pos += 1;
                                    break;
                                }
                                return Err(self.err_here(
                                    "expected ',' or ')' in variant pattern".to_string(),
                                    Some("separate sub-patterns with ','"),
                                ));
                            }
                        }
                        Ok(Pattern::Variant { name: word, args })
                    }
                    _ => Ok(Pattern::Var(word)),
                }
            }
            _ => Err(self.err_at(
                start,
                "expected a pattern".to_string(),
                Some("use _, a name, a literal, or a variant like Some(x)"),
            )),
        }
    }
}

// =====================================================================
// Formatter
// =====================================================================

fn ind(n: usize) -> String {
    "  ".repeat(n)
}

fn fmt_doc(doc: &Option<String>) -> String {
    match doc {
        None => String::new(),
        Some(d) => {
            let mut out = String::new();
            for line in d.lines() {
                if line.is_empty() {
                    out.push_str("///\n");
                } else {
                    out.push_str(&format!("/// {}\n", line));
                }
            }
            out
        }
    }
}

fn fmt_type_decl(t: &TypeDecl) -> String {
    let mut out = fmt_doc(&t.doc);
    match &t.kind {
        TypeKind::Record(fields) => {
            if fields.is_empty() {
                out.push_str(&format!("type {} = {{}}", t.name));
            } else {
                out.push_str(&format!("type {} = {{\n", t.name));
                for (fname, ty) in fields {
                    out.push_str(&format!("  {}: {},\n", fname, ty.display()));
                }
                out.push('}');
            }
        }
        TypeKind::Variant(variants) => {
            out.push_str(&format!("type {} =", t.name));
            for v in variants {
                out.push('\n');
                out.push_str("  | ");
                out.push_str(&v.name);
                if !v.fields.is_empty() {
                    let parts: Vec<String> = v
                        .fields
                        .iter()
                        .map(|f| match &f.name {
                            Some(n) => format!("{}: {}", n, f.ty.display()),
                            None => f.ty.display(),
                        })
                        .collect();
                    out.push_str(&format!("({})", parts.join(", ")));
                }
            }
        }
    }
    out
}

fn fmt_params(params: &[Param]) -> String {
    let parts: Vec<String> = params
        .iter()
        .map(|p| {
            if p.ty.is_unknown() {
                p.name.clone()
            } else {
                format!("{}: {}", p.name, p.ty.display())
            }
        })
        .collect();
    parts.join(", ")
}

fn fmt_effects_dedup(effects: &[String]) -> String {
    let mut seen: HashSet<&str> = HashSet::new();
    let mut uniq: Vec<&str> = Vec::new();
    for e in effects {
        if seen.insert(e.as_str()) {
            uniq.push(e.as_str());
        }
    }
    format!("!{{{}}}", uniq.join(", "))
}

fn fmt_fn_decl(f: &FnDecl) -> String {
    let mut out = fmt_doc(&f.doc);
    out.push_str(&format!("fn {}({})", f.name, fmt_params(&f.params)));
    if let Some(ret) = &f.ret {
        out.push_str(&format!(" -> {}", ret.display()));
    }
    if !f.effects.is_empty() {
        out.push(' ');
        out.push_str(&fmt_effects_dedup(&f.effects));
    }
    out.push(' ');
    out.push_str(&fmt_branch(&f.body, 0, 0));
    out
}

fn fmt_branch(e: &Expr, indent: usize, depth: usize) -> String {
    match &e.kind {
        ExprKind::Block(stmts, tail) => fmt_block(stmts, tail, indent, depth),
        _ => fmt_expr(e, indent, depth),
    }
}

fn fmt_block(
    stmts: &[Stmt],
    tail: &Option<Box<Expr>>,
    indent: usize,
    depth: usize,
) -> String {
    if stmts.is_empty() && tail.is_none() {
        return "{}".to_string();
    }
    if stmts.is_empty() {
        if let Some(t) = tail {
            let ts = fmt_expr(t, indent, depth + 1);
            if !ts.contains('\n') {
                return format!("{{ {} }}", ts);
            }
        }
    }
    let mut lines: Vec<String> = Vec::new();
    for s in stmts {
        lines.push(format!("{}{}", ind(indent + 1), fmt_stmt(s, indent + 1, depth + 1)));
    }
    if let Some(t) = tail {
        lines.push(format!(
            "{}{}",
            ind(indent + 1),
            fmt_expr(t, indent + 1, depth + 1)
        ));
    }
    format!("{{\n{}\n{}}}", lines.join("\n"), ind(indent))
}

fn fmt_stmt(s: &Stmt, indent: usize, depth: usize) -> String {
    match &s.kind {
        StmtKind::Let {
            name,
            mutable,
            ty,
            value,
        } => {
            let kw = if *mutable { "var" } else { "let" };
            let ann = match ty {
                Some(t) => format!(": {}", t.display()),
                None => String::new(),
            };
            format!("{} {}{} = {}", kw, name, ann, fmt_expr(value, indent, depth + 1))
        }
        StmtKind::Assign { name, value } => {
            format!("{} = {}", name, fmt_expr(value, indent, depth + 1))
        }
        StmtKind::Expr(e) => fmt_expr(e, indent, depth),
    }
}

fn prec_of(e: &Expr) -> usize {
    match &e.kind {
        ExprKind::Pipe { .. } => 0,
        ExprKind::Return(_) => 0,
        ExprKind::Binary { op, .. } => match op {
            BinOp::Or => 1,
            BinOp::And => 2,
            BinOp::Eq | BinOp::Ne => 3,
            BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => 4,
            BinOp::Range => 5,
            BinOp::Add | BinOp::Sub => 6,
            BinOp::Mul | BinOp::Div | BinOp::Mod => 7,
        },
        ExprKind::Unary { .. } => 8,
        ExprKind::Call { .. } | ExprKind::Index { .. } | ExprKind::Field { .. }
        | ExprKind::Try(_) => 9,
        _ => 10,
    }
}

fn fmt_with_prec(e: &Expr, indent: usize, min_prec: usize, depth: usize) -> String {
    if depth > 400 {
        return "_".to_string();
    }
    let s = fmt_expr(e, indent, depth);
    if prec_of(e) < min_prec {
        format!("({})", s)
    } else {
        s
    }
}

fn exposed_record(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::RecordLit { .. } => true,
        ExprKind::Binary { left, right, .. } => exposed_record(left) || exposed_record(right),
        ExprKind::Unary { expr, .. } => exposed_record(expr),
        ExprKind::Pipe { left, right } => exposed_record(left) || exposed_record(right),
        ExprKind::Call { func, .. } => exposed_record(func),
        ExprKind::Field { obj, .. } => exposed_record(obj),
        ExprKind::Index { obj, .. } => exposed_record(obj),
        ExprKind::Try(x) => exposed_record(x),
        ExprKind::If { cond, .. } => exposed_record(cond),
        ExprKind::Match { scrut, .. } => exposed_record(scrut),
        ExprKind::For { iter, .. } => exposed_record(iter),
        ExprKind::While { cond, .. } => exposed_record(cond),
        ExprKind::Lambda { body, .. } => {
            !matches!(body.kind, ExprKind::Block(_, _)) && exposed_record(body)
        }
        ExprKind::Return(x) => exposed_record(x),
        _ => false,
    }
}

fn fmt_cond(e: &Expr, indent: usize, depth: usize) -> String {
    let s = fmt_expr(e, indent, depth);
    if exposed_record(e) {
        format!("({})", s)
    } else {
        s
    }
}

fn op_str(op: &BinOp) -> &'static str {
    // local copy to avoid depending on value ordering details
    match op {
        BinOp::Add => "+",
        BinOp::Sub => "-",
        BinOp::Mul => "*",
        BinOp::Div => "/",
        BinOp::Mod => "%",
        BinOp::Eq => "==",
        BinOp::Ne => "!=",
        BinOp::Lt => "<",
        BinOp::Le => "<=",
        BinOp::Gt => ">",
        BinOp::Ge => ">=",
        BinOp::And => "&&",
        BinOp::Or => "||",
        BinOp::Range => "..",
    }
}

fn fmt_pattern(p: &Pattern) -> String {
    match p {
        Pattern::Wildcard => "_".to_string(),
        Pattern::Var(n) => n.clone(),
        Pattern::Int(i) => i.to_string(),
        Pattern::Float(f) => fmt_float(*f),
        Pattern::Bool(b) => b.to_string(),
        Pattern::Text(s) => json_str(s),
        Pattern::Variant { name, args } => {
            if args.is_empty() {
                name.clone()
            } else {
                format!(
                    "{}({})",
                    name,
                    args.iter().map(fmt_pattern).collect::<Vec<_>>().join(", ")
                )
            }
        }
        Pattern::List(pats) => {
            format!("[{}]", pats.iter().map(fmt_pattern).collect::<Vec<_>>().join(", "))
        }
    }
}

fn escape_lit(s: &str) -> String {
    let j = json_str(s);
    if j.len() >= 2 {
        j[1..j.len() - 1].to_string()
    } else {
        j
    }
}

/// Format a list-like construct: items already rendered; inline if all single-line.
fn fmt_join_items(
    items: Vec<String>,
    indent: usize,
    open: &str,
    close: &str,
    spaced: bool,
) -> String {
    if items.is_empty() {
        return format!("{}{}", open, close);
    }
    if items.iter().all(|i| !i.contains('\n')) {
        if spaced {
            return format!("{} {} {}", open, items.join(", "), close);
        }
        return format!("{}{}{}", open, items.join(", "), close);
    }
    let mut out = String::new();
    out.push_str(open);
    out.push('\n');
    for it in &items {
        out.push_str(&format!("{}{},\n", ind(indent + 1), it));
    }
    out.push_str(&format!("{}{}", ind(indent), close));
    out
}

fn fmt_expr(e: &Expr, indent: usize, depth: usize) -> String {
    if depth > 400 {
        return "_".to_string();
    }
    match &e.kind {
        ExprKind::Int(i) => i.to_string(),
        ExprKind::Float(f) => fmt_float(*f),
        ExprKind::Bool(b) => b.to_string(),
        ExprKind::Text(s) => json_str(s),
        ExprKind::Interpolated(parts) => {
            let mut out = String::from("\"");
            for part in parts {
                match part {
                    InterpPart::Lit(s) => out.push_str(&escape_lit(s)),
                    InterpPart::Expr(x) => {
                        out.push('{');
                        out.push_str(&fmt_expr(x, indent, depth + 1));
                        out.push('}');
                    }
                }
            }
            out.push('"');
            out
        }
        ExprKind::List(elems) => {
            let items: Vec<String> = elems
                .iter()
                .map(|x| fmt_expr(x, indent + 1, depth + 1))
                .collect();
            fmt_join_items(items, indent, "[", "]", false)
        }
        ExprKind::MapLit(entries) => {
            let items: Vec<String> = entries
                .iter()
                .map(|(k, v)| {
                    format!(
                        "{}: {}",
                        fmt_expr(k, indent + 1, depth + 1),
                        fmt_expr(v, indent + 1, depth + 1)
                    )
                })
                .collect();
            fmt_join_items(items, indent, "{", "}", true)
        }
        ExprKind::Var(n) => n.clone(),
        ExprKind::Block(stmts, tail) => fmt_block(stmts, tail, indent, depth),
        ExprKind::Binary { op, left, right } => {
            let p = prec_of(e);
            format!(
                "{} {} {}",
                fmt_with_prec(left, indent, p, depth + 1),
                op_str(op),
                fmt_with_prec(right, indent, p + 1, depth + 1)
            )
        }
        ExprKind::Unary { op, expr } => {
            let sym = match op {
                UnOp::Neg => "-",
                UnOp::Not => "!",
            };
            format!("{}{}", sym, fmt_with_prec(expr, indent, 8, depth + 1))
        }
        ExprKind::Call {
            func,
            args,
            type_args,
        } => {
            let mut s = fmt_with_prec(func, indent, 9, depth + 1);
            if !type_args.is_empty() {
                let tas: Vec<String> = type_args.iter().map(|t| t.display()).collect();
                s.push_str(&format!("<{}>", tas.join(", ")));
            }
            if args.is_empty() {
                s.push_str("()");
                return s;
            }
            let rendered: Vec<String> = args
                .iter()
                .map(|a| {
                    let v = fmt_expr(&a.value, indent + 1, depth + 1);
                    match &a.name {
                        Some(n) => format!("{}: {}", n, v),
                        None => v,
                    }
                })
                .collect();
            if rendered.iter().all(|r| !r.contains('\n')) {
                s.push_str(&format!("({})", rendered.join(", ")));
            } else {
                s.push_str("(\n");
                for r in &rendered {
                    s.push_str(&format!("{}{},\n", ind(indent + 1), r));
                }
                s.push_str(&format!("{})", ind(indent)));
            }
            s
        }
        ExprKind::Pipe { .. } => {
            // flatten left-nested chain
            let mut steps: Vec<&Expr> = Vec::new();
            let mut cur: &Expr = e;
            loop {
                match &cur.kind {
                    ExprKind::Pipe { left, right } => {
                        steps.push(right.as_ref());
                        cur = left.as_ref();
                    }
                    _ => break,
                }
            }
            steps.reverse();
            let first = cur;
            if steps.len() >= 2 {
                let mut s = fmt_with_prec(first, indent, 1, depth + 1);
                for step in &steps {
                    s.push_str(&format!(
                        "\n{}|> {}",
                        ind(indent + 1),
                        fmt_with_prec(step, indent + 1, 1, depth + 1)
                    ));
                }
                s
            } else if steps.len() == 1 {
                format!(
                    "{} |> {}",
                    fmt_with_prec(first, indent, 1, depth + 1),
                    fmt_with_prec(steps[0], indent, 1, depth + 1)
                )
            } else {
                fmt_with_prec(first, indent, 1, depth + 1)
            }
        }
        ExprKind::If { cond, then, else_ } => {
            let mut s = format!(
                "if {} {}",
                fmt_cond(cond, indent, depth + 1),
                fmt_branch(then, indent, depth + 1)
            );
            if let Some(el) = else_ {
                s.push_str(" else ");
                s.push_str(&fmt_branch(el, indent, depth + 1));
            }
            s
        }
        ExprKind::Match { scrut, arms } => {
            let ss = fmt_cond(scrut, indent, depth + 1);
            if arms.is_empty() {
                return format!("match {} {{}}", ss);
            }
            let mut out = format!("match {} {{\n", ss);
            for arm in arms {
                out.push_str(&format!(
                    "{}{} => {},\n",
                    ind(indent + 1),
                    fmt_pattern(&arm.pattern),
                    fmt_expr(&arm.body, indent + 1, depth + 1)
                ));
            }
            out.push_str(&format!("{}}}", ind(indent)));
            out
        }
        ExprKind::Field { obj, name } => {
            format!("{}.{}", fmt_with_prec(obj, indent, 9, depth + 1), name)
        }
        ExprKind::Index { obj, index } => {
            format!(
                "{}[{}]",
                fmt_with_prec(obj, indent, 9, depth + 1),
                fmt_expr(index, indent, depth + 1)
            )
        }
        ExprKind::RecordLit { ty, fields, spread } => {
            let prefix = match ty {
                Some(t) => format!("{} ", t),
                None => String::new(),
            };
            let mut items: Vec<String> = Vec::new();
            if let Some(sp) = spread {
                items.push(format!("...{}", fmt_expr(sp, indent + 1, depth + 1)));
            }
            for (fname, v) in fields {
                items.push(format!(
                    "{}: {}",
                    fname,
                    fmt_expr(v, indent + 1, depth + 1)
                ));
            }
            format!("{}{}", prefix, fmt_join_items(items, indent, "{", "}", true))
        }
        ExprKind::Lambda { params, body, effects } => {
            let mut s = format!("fn({})", fmt_params(params));
            if !effects.is_empty() {
                s.push(' ');
                s.push_str(&fmt_effects_dedup(effects));
            }
            s.push(' ');
            s.push_str(&fmt_branch(body, indent, depth + 1));
            s
        }
        ExprKind::Try(inner) => {
            format!("{}?", fmt_with_prec(inner, indent, 9, depth + 1))
        }
        ExprKind::For { var, iter, body } => {
            format!(
                "for {} in {} {}",
                var,
                fmt_cond(iter, indent, depth + 1),
                fmt_branch(body, indent, depth + 1)
            )
        }
        ExprKind::While { cond, body } => {
            format!(
                "while {} {}",
                fmt_cond(cond, indent, depth + 1),
                fmt_branch(body, indent, depth + 1)
            )
        }
        ExprKind::Return(inner) => {
            match &inner.kind {
                ExprKind::Block(stmts, tail) if stmts.is_empty() && tail.is_none() => {
                    "return".to_string()
                }
                _ => format!("return {}", fmt_expr(inner, indent, depth + 1)),
            }
        }
        ExprKind::Spawn(inner) => {
            format!("spawn({})", fmt_expr(inner, indent, depth + 1))
        }
    }
}
