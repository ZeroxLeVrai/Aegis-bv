// Aegis-bv 0.6.1 — parser LLVM IR Rust in-process (chantier P0, roadmap 0.6.1).
//
// Fusionne le lexer (ll_lexer.rs) et le parseur récursif descendant de
// ll_ast.py en un seul binaire : tokens en mémoire (Vec<Token>), aucune
// sérialisation TSV intermédiaire. Émet le Module en JSON compacte sur
// stdout. Sur toute syntaxe non gérée ou ambiguë : exit(2) sans sortie —
// l'appelant Python retombe sur _parse_module_py (fail-soft).
//
// Ce kernel n'est PAS dans la TCB : il ne décide jamais d'un statut ;
// le juge reste Lean 4 + #print axioms. Activation : AEGIS_RUST_PARSE=1.
//
// I/O : texte LLVM IR sur stdin → JSON Module sur stdout.
// Contrat d'équivalence : même AST que ll_ast.Parser sur le corpus de tests ;
// refus identiques (exit(2) → fallback Python qui lève l'erreur canonique).
use std::io::{Read, Write};

// ── Lexer (port de ll_lexer.rs, tokens en mémoire) ─────────────────────────

#[derive(Clone, Debug, PartialEq)]
enum Kind {
    Local, Global, Attr, Meta, Str, CStr, Num, Hex, Id, Punct,
}

#[derive(Clone, Debug)]
struct Token {
    kind: Kind,
    val: String,
    line: u64,
}

fn is_ws(c: u8) -> bool {
    matches!(c, b' ' | b'\t' | b'\n' | b'\r' | 0x0b | 0x0c)
}
fn is_digit(c: u8) -> bool { c.is_ascii_digit() }
fn is_hex(c: u8) -> bool { c.is_ascii_hexdigit() }
fn is_sym_word(c: u8) -> bool {
    c.is_ascii_alphanumeric() || c == b'_' || c == b'-' || c == b'.' || c == b'$'
}
fn is_word(c: u8) -> bool {
    c.is_ascii_alphanumeric() || c == b'_' || c == b'.'
}
fn is_id_start(c: u8) -> bool {
    c.is_ascii_alphabetic() || c == b'_'
}
fn is_punct1(c: u8) -> bool {
    matches!(c, b'{' | b'}' | b'(' | b')' | b'[' | b']' | b'<' | b'>' | b',' | b'=' | b'*' | b':' | b'|')
}
fn utf8_len(c: u8) -> usize {
    if c < 0x80 { 1 }
    else if c >> 5 == 0b110 { 2 }
    else if c >> 4 == 0b1110 { 3 }
    else if c >> 3 == 0b11110 { 4 }
    else { 0 }
}

fn bail() -> ! { std::process::exit(2) }

fn lex(text: &[u8]) -> Vec<Token> {
    let n = text.len();
    let mut toks = Vec::new();
    let mut pos = 0usize;
    let mut line: u64 = 1;

    while pos < n {
        let c = text[pos];

        if is_ws(c) {
            let start = pos;
            while pos < n && is_ws(text[pos]) { pos += 1; }
            line += text[start..pos].iter().filter(|&&b| b == b'\n').count() as u64;
            continue;
        }
        if c == b';' {
            while pos < n && text[pos] != b'\n' { pos += 1; }
            continue;
        }
        if c == b'!' {
            pos += 1;
            while pos < n {
                let b = text[pos];
                if is_ws(b) || matches!(b, b'=' | b'[' | b']' | b'{' | b'}' | b'(' | b')' | b'<' | b'>') {
                    break;
                }
                pos += 1;
            }
            continue;
        }
        if c == b'%' || c == b'@' {
            let start = pos;
            pos += 1;
            let wstart = pos;
            while pos < n && is_sym_word(text[pos]) { pos += 1; }
            if pos == wstart { bail(); }
            let kind = if c == b'%' { Kind::Local } else { Kind::Global };
            toks.push(Token { kind, val: String::from_utf8_lossy(&text[start..pos]).into_owned(), line });
            continue;
        }
        if c == b'#' {
            let start = pos;
            pos += 1;
            let wstart = pos;
            while pos < n && is_word(text[pos]) { pos += 1; }
            if pos == wstart { bail(); }
            toks.push(Token { kind: Kind::Attr, val: String::from_utf8_lossy(&text[start..pos]).into_owned(), line });
            continue;
        }
        if c == b'"' {
            let start = pos;
            pos += 1;
            loop {
                if pos >= n { bail(); }
                let b = text[pos];
                if b == b'"' { pos += 1; break; }
                if b == b'\\' {
                    pos += 1;
                    if pos >= n { bail(); }
                    let l = utf8_len(text[pos]);
                    if l == 0 || pos + l > n { bail(); }
                    pos += l;
                } else {
                    pos += 1;
                }
            }
            toks.push(Token { kind: Kind::Str, val: String::from_utf8_lossy(&text[start..pos]).into_owned(), line });
            continue;
        }
        if c == b'c' && pos + 1 < n && text[pos + 1] == b'"' {
            let start = pos;
            pos += 2;
            let mut closed = false;
            while pos < n {
                if text[pos] == b'"' { pos += 1; closed = true; break; }
                pos += 1;
            }
            if closed {
                toks.push(Token { kind: Kind::CStr, val: String::from_utf8_lossy(&text[start..pos]).into_owned(), line });
                continue;
            }
            pos = start;
        }
        if c == b'-' || is_digit(c) {
            let start = pos;
            if c == b'-' {
                pos += 1;
                if pos >= n || !is_digit(text[pos]) { bail(); }
            }
            while pos < n && is_digit(text[pos]) { pos += 1; }
            if pos < n && text[pos] == b'.' && pos + 1 < n && is_digit(text[pos + 1]) {
                pos += 1;
                while pos < n && is_digit(text[pos]) { pos += 1; }
            }
            if pos < n && text[pos] == b'e' {
                let e = pos;
                let mut q = pos + 1;
                if q < n && (text[q] == b'+' || text[q] == b'-') { q += 1; }
                if q < n && is_digit(text[q]) {
                    while q < n && is_digit(text[q]) { q += 1; }
                    pos = q;
                } else {
                    pos = e;
                }
            }
            toks.push(Token { kind: Kind::Num, val: String::from_utf8_lossy(&text[start..pos]).into_owned(), line });
            continue;
        }
        if c == b'+' {
            if pos + 3 < n && text[pos + 1] == b'0' && text[pos + 2] == b'x' && is_hex(text[pos + 3]) {
                let start = pos;
                pos += 3;
                while pos < n && is_hex(text[pos]) { pos += 1; }
                toks.push(Token { kind: Kind::Hex, val: String::from_utf8_lossy(&text[start..pos]).into_owned(), line });
                continue;
            }
            bail();
        }
        if is_id_start(c) {
            let start = pos;
            pos += 1;
            while pos < n && is_word(text[pos]) { pos += 1; }
            toks.push(Token { kind: Kind::Id, val: String::from_utf8_lossy(&text[start..pos]).into_owned(), line });
            continue;
        }
        if (c == b'<' || c == b'>') && pos + 1 < n && text[pos + 1] == c {
            toks.push(Token { kind: Kind::Punct, val: String::from_utf8_lossy(&text[pos..pos + 2]).into_owned(), line });
            pos += 2;
            continue;
        }
        if is_punct1(c) {
            toks.push(Token { kind: Kind::Punct, val: String::from_utf8_lossy(&text[pos..pos + 1]).into_owned(), line });
            pos += 1;
            continue;
        }
        bail();
    }
    toks
}

// ── Types ───────────────────────────────────────────────────────────────────

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum Ty {
    Int(u64),
    Ptr,
    Token,
    Label,
    Void,
    Vec(u64, Box<Ty>),
    Array(u64, Box<Ty>),
    Struct(Vec<Ty>),
    Named(String),
    Float,
    Double,
    Half,
    Fp128,
    Unknown,
}

impl Ty {
    fn to_json(&self) -> String {
        match self {
            Ty::Int(s) => format!("{{\"kind\":\"int\",\"size\":{}}}", s),
            Ty::Ptr => "{\"kind\":\"ptr\"}".into(),
            Ty::Token => "{\"kind\":\"token\"}".into(),
            Ty::Label => "{\"kind\":\"label\"}".into(),
            Ty::Void => "{\"kind\":\"void\"}".into(),
            Ty::Vec(n, inner) => format!("{{\"kind\":\"vec\",\"size\":{},\"inner\":{}}}", n, inner.to_json()),
            Ty::Array(n, inner) => format!("{{\"kind\":\"array\",\"size\":{},\"inner\":{}}}", n, inner.to_json()),
            Ty::Struct(fields) => {
                let parts: Vec<String> = fields.iter().map(|f| f.to_json()).collect();
                format!("{{\"kind\":\"struct\",\"inner\":[{}]}}", parts.join(","))
            }
            Ty::Named(name) => format!("{{\"kind\":\"named\",\"name\":{}}}", json_str(name)),
            Ty::Float => "{\"kind\":\"float\"}".into(),
            Ty::Double => "{\"kind\":\"double\"}".into(),
            Ty::Half => "{\"kind\":\"half\"}".into(),
            Ty::Fp128 => "{\"kind\":\"fp128\"}".into(),
            Ty::Unknown => "{\"kind\":\"unknown\"}".into(),
        }
    }
}

/// Table d'interning des types (0.6.1) : chaque type unique n'est sérialisé
/// qu'une seule fois dans `types`, les occurrences référencent son index.
/// Réduit drastiquement la taille du JSON et le coût json.loads + hydratation
/// côté Python sur les gros modules (types iN répétées des milliers de fois).
#[derive(Default)]
struct TypeInterner {
    map: std::collections::HashMap<Ty, usize>,
    list: Vec<Ty>,
}

impl TypeInterner {
    fn intern(&mut self, ty: &Ty) -> usize {
        if let Some(&i) = self.map.get(ty) {
            return i;
        }
        let i = self.list.len();
        self.map.insert(ty.clone(), i);
        self.list.push(ty.clone());
        i
    }
    fn table_json(&self) -> String {
        let parts: Vec<String> = self.list.iter().map(|t| t.to_json()).collect();
        parts.join(",")
    }
}

fn json_str(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\t' => out.push_str("\\t"),
            '\r' => out.push_str("\\r"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

// ── AST ─────────────────────────────────────────────────────────────────────

#[derive(Clone, Debug)]
struct Inst {
    op: String,
    dst: Option<String>,
    ty: Ty,
    flags: Vec<String>,
    ops: Vec<String>,
    extra: Option<Ty>,
    text: String,
    line_first: Option<u64>,
    line_last: Option<u64>,
}

impl Inst {
    fn to_json(&self, ti: &mut TypeInterner) -> String {
        let dst = match &self.dst {
            Some(d) => json_str(d),
            None => "null".into(),
        };
        let flags: Vec<String> = self.flags.iter().map(|f| json_str(f)).collect();
        let ops: Vec<String> = self.ops.iter().map(|o| json_str(o)).collect();
        let ty_idx = ti.intern(&self.ty);
        let extra = match &self.extra {
            Some(t) => ti.intern(t).to_string(),
            None => "null".into(),
        };
        let lf = match self.line_first { Some(l) => l.to_string(), None => "null".into() };
        let ll = match self.line_last { Some(l) => l.to_string(), None => "null".into() };
        format!(
            "{{\"op\":{},\"dst\":{},\"type\":{},\"flags\":[{}],\"ops\":[{}],\"extra\":{},\"text\":{},\"line_first\":{},\"line_last\":{}}}",
            json_str(&self.op), dst, ty_idx, flags.join(","), ops.join(","),
            extra, json_str(&self.text), lf, ll
        )
    }
}

#[derive(Clone, Debug)]
struct Block {
    label: String,
    insts: Vec<Inst>,
}

impl Block {
    fn to_json(&self, ti: &mut TypeInterner) -> String {
        let insts: Vec<String> = self.insts.iter().map(|i| i.to_json(ti)).collect();
        format!("{{\"label\":{},\"insts\":[{}]}}", json_str(&self.label), insts.join(","))
    }
}

#[derive(Clone, Debug)]
struct Func {
    name: String,
    ret_type: Ty,
    params: Vec<(Option<String>, Ty)>,
    blocks: Vec<Block>,
    line_first: Option<u64>,
    line_last: Option<u64>,
    noalias_params: Vec<String>,
}

impl Func {
    fn to_json(&self, ti: &mut TypeInterner) -> String {
        let params: Vec<String> = self.params.iter().map(|(n, t)| {
            let nj = match n { Some(n) => json_str(n), None => "null".into() };
            format!("[{},{}]", nj, ti.intern(t))
        }).collect();
        let blocks: Vec<String> = self.blocks.iter().map(|b| b.to_json(ti)).collect();
        let noalias: Vec<String> = self.noalias_params.iter().map(|n| json_str(n)).collect();
        let lf = match self.line_first { Some(l) => l.to_string(), None => "null".into() };
        let ll = match self.line_last { Some(l) => l.to_string(), None => "null".into() };
        format!(
            "{{\"name\":{},\"ret_type\":{},\"params\":[{}],\"blocks\":[{}],\"line_first\":{},\"line_last\":{},\"noalias_params\":[{}]}}",
            json_str(&self.name), ti.intern(&self.ret_type), params.join(","),
            blocks.join(","), lf, ll, noalias.join(",")
        )
    }
}

#[derive(Default)]
struct Module {
    functions: Vec<Func>,
    declares: Vec<String>,
}

impl Module {
    fn to_json(&self) -> String {
        let mut ti = TypeInterner::default();
        let funcs: Vec<String> = self.functions.iter().map(|f| f.to_json(&mut ti)).collect();
        let decls: Vec<String> = self.declares.iter().map(|d| json_str(d)).collect();
        format!("{{\"types\":[{}],\"functions\":[{}],\"declares\":[{}]}}",
                ti.table_json(), funcs.join(","), decls.join(","))
    }
}

// ── Utilitaires de parsing ──────────────────────────────────────────────────

fn split_top(s: &str) -> Vec<String> {
    let mut parts = Vec::new();
    let mut depth = 0i32;
    let mut cur = String::new();
    for ch in s.chars() {
        match ch {
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth -= 1,
            _ => {}
        }
        if ch == ',' && depth == 0 {
            let p = cur.trim().to_string();
            if !p.is_empty() { parts.push(p); }
            cur.clear();
        } else {
            cur.push(ch);
        }
    }
    let p = cur.trim().to_string();
    if !p.is_empty() { parts.push(p); }
    parts
}

fn parse_type(text: &str) -> Result<Ty, ()> {
    let t = text.trim();
    // iN
    if t.starts_with('i') && t.len() > 1 && t[1..].chars().all(|c| c.is_ascii_digit()) {
        if let Ok(size) = t[1..].parse::<u64>() {
            return Ok(Ty::Int(size));
        }
    }
    match t {
        "ptr" => return Ok(Ty::Ptr),
        "token" => return Ok(Ty::Token),
        "label" => return Ok(Ty::Label),
        "void" => return Ok(Ty::Void),
        "float" => return Ok(Ty::Float),
        "double" => return Ok(Ty::Double),
        "half" => return Ok(Ty::Half),
        "fp128" => return Ok(Ty::Fp128),
        _ => {}
    }
    // <N x T>
    if t.starts_with('<') && t.ends_with('>') {
        let inner = &t[1..t.len() - 1];
        // chercha "N x "
        if let Some(xpos) = inner.find(" x ") {
            let n_str = inner[..xpos].trim();
            if let Ok(n) = n_str.parse::<u64>() {
                let rest = inner[xpos + 3..].trim();
                if let Ok(it) = parse_type(rest) {
                    return Ok(Ty::Vec(n, Box::new(it)));
                }
            }
        }
        return Err(());
    }
    // [N x T]
    if t.starts_with('[') && t.ends_with(']') {
        let inner = &t[1..t.len() - 1];
        if let Some(xpos) = inner.find(" x ") {
            let n_str = inner[..xpos].trim();
            if let Ok(n) = n_str.parse::<u64>() {
                let rest = inner[xpos + 3..].trim();
                if let Ok(it) = parse_type(rest) {
                    return Ok(Ty::Array(n, Box::new(it)));
                }
            }
        }
        return Err(());
    }
    // { ... }
    if t.starts_with('{') && t.ends_with('}') {
        let inner = &t[1..t.len() - 1];
        let parts = split_top(inner);
        let mut fields = Vec::new();
        for p in parts {
            match parse_type(&p) {
                Ok(f) => fields.push(f),
                Err(_) => return Err(()),
            }
        }
        return Ok(Ty::Struct(fields));
    }
    // %named
    if t.starts_with('%') {
        return Ok(Ty::Named(t.to_string()));
    }
    Err(())
}

fn split_ty_op(rest: &str) -> Result<(Ty, String), ()> {
    let mut depth = 0i32;
    let chars: Vec<char> = rest.chars().collect();
    for (idx, &ch) in chars.iter().enumerate() {
        match ch {
            '<' | '[' | '{' => depth += 1,
            '>' | ']' | '}' => depth -= 1,
            ' ' if depth == 0 => {
                let ty_str: String = chars[..idx].iter().collect();
                let op_str: String = chars[idx + 1..].iter().collect();
                let ty = parse_type(ty_str.trim())?;
                return Ok((ty, op_str.trim().to_string()));
            }
            _ => {}
        }
    }
    Err(())
}

// ── Parser ──────────────────────────────────────────────────────────────────

struct Parser {
    // lines: regroupement de tokens par ligne physique
    lines: Vec<Vec<Token>>,
    spans: Vec<Option<(u64, u64)>>,
    module: Module,
}

const TERM_OPS: &[&str] = &["ret", "br", "switch", "invoke", "unreachable", "indirectbr", "callbr", "resume"];
const BARRIER_OPS: &[&str] = &["call", "load", "store", "getelementptr", "alloca", "phi", "atomicrmw", "cmpxchg", "fence", "va_arg", "landingpad"];
const BINARY_OPS: &[&str] = &["add", "sub", "mul", "shl", "lshr", "ashr", "and", "or", "xor", "udiv", "urem", "sdiv", "srem", "fadd", "fsub", "fmul", "fdiv"];
const CONV_OPS: &[&str] = &["zext", "sext", "trunc", "fptrunc", "fpext", "fptoui", "fptosi", "uitofp", "sitofp", "ptrtoint", "inttoptr", "bitcast", "addrspacecast"];
const FLAG_OPS: &[&str] = &["nuw", "nsw", "exact", "disjoint", "fast", "nnan", "ninf", "nsz", "arcp", "contract", "afn", "reassoc"];

impl Parser {
    fn new(toks: Vec<Token>) -> Parser {
        // Regrouper les tokens par ligne (comme _Lines en Python)
        let mut lines: Vec<Vec<Token>> = Vec::new();
        let mut spans: Vec<Option<(u64, u64)>> = Vec::new();
        let mut cur: Vec<Token> = Vec::new();
        let mut first: Option<u64> = None;
        let mut last: Option<u64> = None;
        let mut cur_line: u64 = 0;

        for tok in toks {
            if cur_line == 0 {
                cur_line = tok.line;
            }
            if tok.line > cur_line {
                if !cur.is_empty() {
                    lines.push(std::mem::take(&mut cur));
                    spans.push(Some((first.unwrap(), last.unwrap())));
                }
                while lines.len() + 1 < tok.line as usize {
                    lines.push(Vec::new());
                    spans.push(None);
                }
                cur_line = tok.line;
                first = None;
                last = None;
            }
            if first.is_none() { first = Some(tok.line); }
            last = Some(tok.line);
            cur.push(tok);
        }
        if !cur.is_empty() {
            lines.push(cur);
            spans.push(Some((first.unwrap(), last.unwrap())));
        }

        Parser { lines, spans, module: Module::default() }
    }

    fn text_of(&self, ln: &[Token], start: usize) -> String {
        let vals: Vec<&str> = ln[start..].iter().map(|t| t.val.as_str()).collect();
        let mut s = vals.join(" ");
        // rstrip(" ,")
        while s.ends_with(' ') || s.ends_with(',') {
            s.pop();
        }
        s
    }

    fn parse(mut self) -> Result<Module, ()> {
        let mut i = 0usize;
        let n = self.lines.len();
        while i < n {
            let ln = &self.lines[i];
            if ln.is_empty() { i += 1; continue; }
            let head = ln[0].val.as_str();
            if head == "define" {
                i = self.parse_function(i)?;
            } else if head == "declare" {
                let vals: Vec<&str> = ln.iter().map(|t| t.val.as_str()).collect();
                self.module.declares.push(vals.join(" "));
                i += 1;
            } else {
                i += 1;
            }
        }
        Ok(self.module)
    }

    fn parse_params(&self, text: &str) -> Result<Vec<(Option<String>, Ty)>, ()> {
        let mut params = Vec::new();
        for p in split_top(text) {
            let p = p.trim();
            if p.is_empty() { continue; }
            let toks: Vec<&str> = p.split_whitespace().collect();
            let mut ty = None;
            let mut k = 0usize;
            for kk in 1..=toks.len() {
                let candidate = toks[..kk].join(" ");
                if let Ok(t) = parse_type(&candidate) {
                    ty = Some(t);
                    k = kk;
                    break;
                }
            }
            let ty = ty.ok_or(())?;
            let rest = &toks[k..];
            let pname = if !rest.is_empty() && rest[rest.len() - 1].starts_with('%') {
                Some(rest[rest.len() - 1][1..].to_string())
            } else {
                None
            };
            params.push((pname, ty));
        }
        Ok(params)
    }

    fn noalias_names(&self, text: &str) -> Vec<String> {
        let mut out = Vec::new();
        for p in split_top(text) {
            let toks: Vec<&str> = p.split_whitespace().collect();
            if toks.contains(&"noalias") {
                for t in toks {
                    if t.starts_with('%') {
                        let name = t[1..].to_string();
                        if !out.contains(&name) { out.push(name); }
                    }
                }
            }
        }
        out
    }

    fn parse_function(&mut self, mut i: usize) -> Result<usize, ()> {
        let ln = self.lines[i].clone();
        let txt = self.text_of(&ln, 0);

        // Parser l'en-tête define : define [attrs] <ret-ty> @name(<params>) [fn-attrs] {
        // On cherche @name( ... ) {
        let at_pos = txt.find('@').ok_or(())?;
        let before_at = txt[..at_pos].trim();
        // ret_ty = le dernier token de type avant @ (en ignorant les attrs)
        let ret_ty = self.parse_ret_type(before_at)?;
        let after_at = &txt[at_pos + 1..];
        let paren_open = after_at.find('(').ok_or(())?;
        let name: String = after_at[..paren_open].chars().take_while(|c| c.is_alphanumeric() || *c == '_' || *c == '.' || *c == '-' || *c == '$').collect();
        if name.is_empty() { return Err(()); }
        let after_name = &after_at[paren_open..];
        // trouver la parenthèse fermante correspondante
        let mut depth = 0i32;
        let mut paren_close = None;
        for (idx, ch) in after_name.char_indices() {
            match ch {
                '(' => depth += 1,
                ')' => {
                    depth -= 1;
                    if depth == 0 { paren_close = Some(idx); break; }
                }
                _ => {}
            }
        }
        let paren_close = paren_close.ok_or(())?;
        let params_str = &after_name[1..paren_close];
        let params = self.parse_params(params_str)?;
        let noalias = self.noalias_names(params_str);

        let mut func = Func {
            name,
            ret_type: ret_ty,
            params,
            blocks: Vec::new(),
            line_first: self.spans.get(i).and_then(|s| s.map(|(a, _)| a)),
            line_last: None,
            noalias_params: noalias,
        };

        i += 1;
        let mut cur = Block { label: "entry".into(), insts: Vec::new() };
        let n = self.lines.len();
        while i < n {
            let ln = self.lines[i].clone();
            if ln.is_empty() { i += 1; continue; }
            let first_val = ln[0].val.as_str();
            if first_val == "define" { break; }
            if first_val == "}" {
                if let Some(Some((a, _))) = self.spans.get(i) {
                    func.line_last = Some(*a);
                }
                func.blocks.push(cur);
                self.module.functions.push(func);
                return Ok(i + 1);
            }
            // label : "name:", "3:" ou "\"quoted label:\""
            if ln.len() >= 2 && (ln[0].kind == Kind::Id || ln[0].kind == Kind::Num || ln[0].kind == Kind::Str)
                && ln[1].val == ":" {
                func.blocks.push(cur);
                cur = Block { label: first_val.to_string(), insts: Vec::new() };
                i += 1;
                continue;
            }
            if let Ok(inst) = self.parse_inst(&ln) {
                if let Some(inst) = inst {
                    let mut inst = inst;
                    if let Some(Some((a, b))) = self.spans.get(i) {
                        inst.line_first = Some(*a);
                        inst.line_last = Some(*b);
                    }
                    cur.insts.push(inst);
                }
            }
            i += 1;
        }
        func.blocks.push(cur);
        self.module.functions.push(func);
        Ok(i)
    }

    fn parse_ret_type(&self, before_at: &str) -> Result<Ty, ()> {
        // before_at = "define [attrs]* <ret-ty>" — on prend le plus long
        // préfixe qui parse comme un type, en partant de la fin.
        let toks: Vec<&str> = before_at.split_whitespace().collect();
        if toks.is_empty() || toks[0] != "define" { return Err(()); }
        // Essayer du plus long au plus court après "define"
        for k in (1..toks.len()).rev() {
            let candidate = toks[1..=k].join(" ");
            if let Ok(ty) = parse_type(&candidate) {
                return Ok(ty);
            }
        }
        Err(())
    }

    fn parse_inst(&self, ln: &[Token]) -> Result<Option<Inst>, ()> {
        let txt = self.text_of(ln, 0);
        let kinds: Vec<&Kind> = ln.iter().map(|t| &t.kind).collect();
        let vals: Vec<&str> = ln.iter().map(|t| t.val.as_str()).collect();

        let mut dst: Option<String> = None;
        let mut start = 0usize;
        if !kinds.is_empty() && *kinds[0] == Kind::Local && ln.len() >= 2 && ln[1].val == "=" {
            dst = Some(vals[0][1..].to_string());
            start = 2;
        }
        if start >= vals.len() { return Ok(None); }
        let kw = vals[start];
        let rest: Vec<&str> = vals[start + 1..].to_vec();
        let rest_txt = rest.join(" ");

        if TERM_OPS.contains(&kw) {
            return Ok(Some(Inst {
                op: kw.to_string(), dst, ty: Ty::Void, flags: vec![],
                ops: vec![rest_txt.clone()], extra: None, text: txt,
                line_first: None, line_last: None,
            }));
        }
        if BARRIER_OPS.contains(&kw) || kw == "fence" {
            return self.parse_barrier(kw, dst, &rest_txt, txt).map(Some);
        }
        if BINARY_OPS.contains(&kw) {
            return self.parse_binary(kw, dst, &rest_txt, txt).map(Some);
        }
        if kw == "icmp" {
            return self.parse_icmp(dst, &rest_txt, txt).map(Some);
        }
        if kw == "select" {
            return self.parse_select(dst, &rest_txt, txt).map(Some);
        }
        if CONV_OPS.contains(&kw) {
            return self.parse_conv(kw, dst, &rest_txt, txt).map(Some);
        }
        if kw == "freeze" {
            let (ty, op) = split_ty_op(&rest_txt)?;
            return Ok(Some(Inst {
                op: "freeze".into(), dst, ty, flags: vec![], ops: vec![op],
                extra: None, text: txt, line_first: None, line_last: None,
            }));
        }
        if kw == "extractvalue" || kw == "insertvalue" {
            return Ok(Some(Inst {
                op: kw.to_string(), dst, ty: Ty::Unknown, flags: vec![],
                ops: vec![rest_txt.clone()], extra: None, text: txt,
                line_first: None, line_last: None,
            }));
        }
        // instruction non reconnue : barrière générique
        Ok(Some(Inst {
            op: "other".into(), dst, ty: Ty::Unknown, flags: vec![],
            ops: vec![rest_txt.clone()], extra: None, text: txt,
            line_first: None, line_last: None,
        }))
    }

    fn parse_binary(&self, kw: &str, dst: Option<String>, rest: &str, txt: String) -> Result<Inst, ()> {
        let mut flags = Vec::new();
        let toks: Vec<&str> = rest.split_whitespace().collect();
        let mut j = 0usize;
        while j < toks.len() && FLAG_OPS.contains(&toks[j]) {
            flags.push(toks[j].to_string());
            j += 1;
        }
        let rest2 = toks[j..].join(" ");
        let (ty, ops) = split_ty_op(&rest2)?;
        let op_list: Vec<String> = split_top(&ops).into_iter().map(|o| o.trim().to_string()).collect();
        Ok(Inst {
            op: kw.to_string(), dst, ty, flags, ops: op_list, extra: None,
            text: txt, line_first: None, line_last: None,
        })
    }

    fn parse_icmp(&self, dst: Option<String>, rest: &str, txt: String) -> Result<Inst, ()> {
        let mut flags = Vec::new();
        let mut rest = rest.to_string();
        if rest.starts_with("samesign ") {
            flags.push("samesign".to_string());
            rest = rest["samesign ".len()..].trim().to_string();
        }
        let mut parts = rest.splitn(2, char::is_whitespace);
        let pred = parts.next().ok_or(())?.to_string();
        let rest2 = parts.next().unwrap_or("").to_string();
        if rest2.is_empty() { return Err(()); }
        let (ty, ops) = split_ty_op(&rest2)?;
        let _ = ty; // icmp retourne i1
        let mut op_list = vec![pred];
        op_list.extend(split_top(&ops).into_iter().map(|o| o.trim().to_string()));
        Ok(Inst {
            op: "icmp".into(), dst, ty: Ty::Int(1), flags, ops: op_list,
            extra: None, text: txt, line_first: None, line_last: None,
        })
    }

    fn parse_select(&self, dst: Option<String>, rest: &str, txt: String) -> Result<Inst, ()> {
        let parts = split_top(rest);
        if parts.len() != 3 { return Err(()); }
        let (_ct, cop) = split_ty_op(&parts[0])?;
        let (at, aop) = split_ty_op(&parts[1])?;
        let (_bt, bop) = split_ty_op(&parts[2])?;
        Ok(Inst {
            op: "select".into(), dst, ty: at, flags: vec![],
            ops: vec![cop, aop, bop], extra: None, text: txt,
            line_first: None, line_last: None,
        })
    }

    fn parse_conv(&self, kw: &str, dst: Option<String>, rest: &str, txt: String) -> Result<Inst, ()> {
        // <src-ty> <op> to <dst-ty>
        let to_pos = rest.rfind(" to ").ok_or(())?;
        let before_to = rest[..to_pos].trim();
        let dst_ty_str = rest[to_pos + 4..].trim();
        let dst_ty = parse_type(dst_ty_str)?;
        // avant "to" : <src-ty> <op>
        let (src_ty, op) = split_ty_op(before_to)?;
        Ok(Inst {
            op: kw.to_string(), dst, ty: dst_ty, flags: vec![], ops: vec![op],
            extra: Some(src_ty), text: txt, line_first: None, line_last: None,
        })
    }

    fn parse_barrier(&self, kw: &str, dst: Option<String>, rest: &str, txt: String) -> Result<Inst, ()> {
        let mut ty = Ty::Unknown;
        let mut ops = vec![rest.to_string()];
        let mut flags: Vec<String> = Vec::new();
        match kw {
            "load" => {
                // [volatile|atomic]* <ty>, <ptr>
                let mut r = rest;
                for prefix in ["volatile ", "atomic "] {
                    while r.starts_with(prefix) { r = r[prefix.len()..].trim_start(); }
                }
                if let Some(comma) = r.find(',') {
                    if let Ok(t) = parse_type(r[..comma].trim()) {
                        ty = t;
                        ops = vec![r[comma + 1..].trim().to_string()];
                    }
                }
            }
            "store" => {
                let mut r = rest;
                for prefix in ["volatile ", "atomic "] {
                    while r.starts_with(prefix) { r = r[prefix.len()..].trim_start(); }
                }
                // <ty> <val>, <ptr>
                if let Ok((t, after_ty)) = split_ty_op(r) {
                    if let Some(comma) = after_ty.find(',') {
                        ty = t;
                        ops = vec![
                            after_ty[..comma].trim().to_string(),
                            after_ty[comma + 1..].trim().to_string(),
                        ];
                    }
                }
            }
            "getelementptr" => {
                let mut r = rest;
                let mut fl = Vec::new();
                for prefix in ["inbounds ", "inrange "] {
                    while r.starts_with(prefix) {
                        fl.push(prefix.trim().to_string());
                        r = r[prefix.len()..].trim_start();
                    }
                }
                flags = fl;
                if let Some(comma) = r.find(',') {
                    if let Ok(t) = parse_type(r[..comma].trim()) {
                        ty = t;
                        ops = split_top(&r[comma + 1..]).into_iter().map(|o| o.trim().to_string()).collect();
                    }
                }
            }
            "call" => {
                // [tail|musttail|notail]* [<args>*] <ty> @name(<params>)
                let mut r = rest;
                for prefix in ["tail ", "musttail ", "notail "] {
                    while r.starts_with(prefix) { r = r[prefix.len()..].trim_start(); }
                }
                if let Some(at) = r.find('@') {
                    let before_at = r[..at].trim();
                    // le type est le dernier token avant @ (aprèrs d'éventuels <...>)
                    let toks: Vec<&str> = before_at.split_whitespace().collect();
                    for k in (1..=toks.len()).rev() {
                        let candidate = toks[..k].join(" ");
                        if let Ok(t) = parse_type(&candidate) {
                            ty = t;
                            let params_start = r[at..].find('(').map(|p| at + p).unwrap_or(at);
                            let params_end = r[params_start..].rfind(')').map(|p| params_start + p).unwrap_or(r.len());
                            if params_end > params_start {
                                ops = vec![
                                    format!("@{}", &r[at + 1..params_start].trim()),
                                    r[params_start + 1..params_end].to_string(),
                                ];
                            }
                            break;
                        }
                    }
                }
            }
            "phi" => {
                if let Some(bracket) = rest.find('[') {
                    if let Ok(t) = parse_type(rest[..bracket].trim()) {
                        ty = t;
                        ops = vec![rest.to_string()];
                    }
                }
            }
            _ => {}
        }
        Ok(Inst {
            op: kw.to_string(), dst, ty, flags, ops, extra: None, text: txt,
            line_first: None, line_last: None,
        })
    }
}

fn main() {
    let mut text = Vec::new();
    if std::io::stdin().read_to_end(&mut text).is_err() {
        bail();
    }
    let toks = lex(&text);
    let parser = Parser::new(toks);
    match parser.parse() {
        Ok(module) => {
            let json = module.to_json();
            let mut stdout = std::io::stdout();
            if stdout.write_all(json.as_bytes()).is_err() || stdout.flush().is_err() {
                bail();
            }
        }
        Err(_) => bail(),
    }
}
