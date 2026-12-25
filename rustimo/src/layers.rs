//! layers.rs -- the three notation systems of i-1 and the system documents that connect them (counterpart of pymo/layers.py).
//!
//!   bin   only  1 0 .  space ( ) newline
//!         numeral      1011  1.01                (<= 1 radix point)
//!         symbol       .B.                       B = a bit string (the code of the symbol, see doc 1)
//!         markers      .  =  ↦      ..  =  ≔      ...  =  ∶
//!   spec  unicode glyphs; the notation of the prelude (lib/*.imo); `⍝` starts a comment
//!   hum   ASCII/TeX-like notation (hum.rs)
//!
//!   doc 1   [spec sbl] := [bin sbl]            one line per symbol
//!   doc 2   [hum sbl]  := [spec sbl] or [bin sbl] ...
use crate::base::*;
use crate::syntax::*;
use std::collections::BTreeMap;

// ---------------------------------------------------------------- doc 1
#[derive(Clone)]
pub struct Doc1 {
    pub s2b: BTreeMap<String, String>,
    pub b2s: BTreeMap<String, String>,
    /// program-local symbols, in the order their codes were given
    pub local: Vec<(String, String)>,
    /// the greatest code as a number; 0: not known
    top: u128,
}

/// .B. with B a non-empty bit string
pub fn is_bin_sym(s: &str) -> bool {
    let cs: Vec<char> = s.chars().collect();
    cs.len() >= 3 && cs[0] == '.' && cs[cs.len() - 1] == '.' && cs[1..cs.len() - 1].iter().all(|&c| c == '0' || c == '1')
}

impl Doc1 {
    pub fn empty() -> Doc1 {
        Doc1 { s2b: BTreeMap::new(), b2s: BTreeMap::new(), local: vec![], top: 0 }
    }

    pub fn parse(text: &str) -> R<Doc1> {
        let mut d = Doc1::empty();
        for ln0 in text.split('\n') {
            let ln = strip(ln0);
            if ln.is_empty() || ln.starts_with('⍝') {
                continue;
            }
            let parts: Vec<&str> = ln.split(" := ").collect();
            if parts.len() != 2 {
                return parse_err(format!("doc1: bad line {}", py_repr(ln)));
            }
            let a = strip(parts[0]);
            let b = strip(parts[1]);
            if !is_bin_sym(b) {
                return parse_err(format!("doc1: bad binary symbol {}", py_repr(b)));
            }
            if d.s2b.contains_key(a) || d.b2s.contains_key(b) {
                return parse_err(format!("doc1: duplicate {} / {}", a, b));
            }
            d.s2b.insert(a.to_string(), b.to_string());
            d.b2s.insert(b.to_string(), a.to_string());
        }
        Ok(d)
    }


    /// the next free code:  .<max + 1 in binary>.
    fn next_code(&mut self) -> String {
        if self.top == 0 {
            self.top = self.b2s.keys().map(|b| code_number(b)).max().unwrap_or(0);
        }
        self.top += 1;
        format!(".{:b}.", self.top)
    }

    /// the code of a symbol; a new local code is given when allowed
    pub fn code(&mut self, name: &str, allow_new: bool) -> R<String> {
        if let Some(b) = self.s2b.get(name) {
            return Ok(b.clone());
        }
        if !allow_new {
            return parse_err(format!("{} has no binary symbol in doc 1", py_repr(name)));
        }
        let b = self.next_code();
        self.s2b.insert(name.to_string(), b.clone());
        self.b2s.insert(b.clone(), name.to_string());
        self.local.push((name.to_string(), b.clone()));
        Ok(b)
    }

    /// the name of the local code with these digits: the one that it has, or a new one for the function f
    pub fn name_code(&mut self, digits: &str, f: &str) -> String {
        let b = format!(".{}.", digits);
        if let Some(n) = self.b2s.get(&b) {
            return n.clone();
        }
        let name = format!("{}‹{}›", f, self.local.len());
        self.s2b.insert(name.clone(), b.clone());
        self.b2s.insert(b.clone(), name.clone());
        self.local.push((name.clone(), b));
        self.top = 0; // (it may be the greatest code)
        name
    }

    /// add a symbol of a program-local table (not counted as a symbol the program created)
    pub fn add_local(&mut self, a: &str, b: &str) {
        self.s2b.insert(a.to_string(), b.to_string());
        self.b2s.insert(b.to_string(), a.to_string());
        self.top = 0;
    }

    /// other names for local symbols, with the same codes
    pub fn rename(&mut self, m: &std::collections::HashMap<String, String>) {
        for (a, b) in self.local.iter_mut() {
            if let Some(new) = m.get(a) {
                self.s2b.remove(a);
                self.s2b.insert(new.clone(), b.clone());
                self.b2s.insert(b.clone(), new.clone());
                *a = new.clone();
            }
        }
    }

    /// drop the local symbols after the first k
    pub fn forget(&mut self, k: usize) {
        for (a, b) in self.local.drain(k..) {
            self.s2b.remove(&a);
            self.b2s.remove(&b);
        }
        self.top = 0;
    }

    /// the local table as text, in the format of doc 1
    pub fn render(&self, header: &[&str]) -> String {
        let mut out = String::new();
        for h in header {
            out.push_str(&format!("⍝ {}\n", h));
        }
        for (a, b) in &self.local {
            out.push_str(&format!("{} := {}\n", a, b));
        }
        out
    }
}

/// a symbol code as a binary number
fn code_number(b: &str) -> u128 {
    b[1..b.len() - 1].chars().fold(0, |v, c| v * 2 + (c == '1') as u128)
}

// ---------------------------------------------------------------- bin lexer / translators
enum BTok {
    Nl,
    Open,
    Close,
    Num(String),
    Mark(String),
    Sym(String),
}

fn reserved_spec(s: &str) -> Option<&'static str> {
    match s {
        "." => Some("↦"),
        ".." => Some("≔"),
        "..." => Some("∶"),
        _ => None,
    }
}

fn reserved_bin(s: &str) -> Option<&'static str> {
    match s {
        "↦" => Some("."),
        "≔" => Some(".."),
        "∶" => Some("..."),
        _ => None,
    }
}

fn lex_bin(text: &str) -> R<Vec<BTok>> {
    let cs: Vec<char> = text.chars().collect();
    let mut i = 0;
    let mut d: i64 = 0;
    let mut out = vec![];
    while i < cs.len() {
        let c = cs[i];
        if c == ' ' || c == '\t' || c == '\r' {
            i += 1;
        } else if c == '\n' {
            if d == 0 {
                out.push(BTok::Nl);
            }
            i += 1;
        } else if c == '(' {
            out.push(BTok::Open);
            d += 1;
            i += 1;
        } else if c == ')' {
            out.push(BTok::Close);
            d -= 1;
            i += 1;
        } else if c == '0' || c == '1' || c == '.' {
            let mut j = i;
            while j < cs.len() && (cs[j] == '0' || cs[j] == '1' || cs[j] == '.') {
                j += 1;
            }
            let s: String = cs[i..j].iter().collect();
            let pts = s.chars().filter(|&x| x == '.').count();
            if reserved_spec(&s).is_some() {
                out.push(BTok::Mark(s));
            } else if pts <= 1 {
                out.push(BTok::Num(s));
            } else if is_bin_sym(&s) {
                out.push(BTok::Sym(s));
            } else {
                return parse_err(format!("bad binary token {}", py_repr(&s)));
            }
            i = j;
        } else {
            return parse_err(format!("character {} is not part of the binary notation", py_repr(&c.to_string())));
        }
    }
    Ok(out)
}

/// tokens to text (spaces only between atoms; newlines kept).  None stands for a newline.
fn render_toks(toks: &[Option<String>]) -> String {
    let mut out = String::new();
    let mut first = true;
    for t in toks {
        match t {
            None => {
                out.push('\n');
                first = true;
            }
            Some(t) => {
                if !(t == ")" || first) {
                    out.push(' ');
                }
                out.push_str(t);
                first = t == "(";
            }
        }
    }
    out
}

/// bin text -> spec text, through doc 1 (and the program's local table)
pub fn bin_to_spec_text(text: &str, d: &Doc1) -> R<String> {
    let mut toks: Vec<Option<String>> = vec![];
    for t in lex_bin(text)? {
        toks.push(match t {
            BTok::Nl => None,
            BTok::Open => Some("(".to_string()),
            BTok::Close => Some(")".to_string()),
            BTok::Num(s) => Some(s),
            BTok::Mark(s) => reserved_spec(&s).map(|r| r.to_string()),
            BTok::Sym(s) => match d.b2s.get(&s) {
                Some(n) => Some(n.clone()),
                None => return parse_err(format!("binary symbol {} is not defined in doc 1 (or the local table)", s)),
            },
        });
    }
    Ok(render_toks(&toks))
}

/// the statements re-spelled in bin notation; new program-local symbols get codes in order of first use
pub fn spec_statements_to_bin_text(sts: &[Stmt], d: &mut Doc1, allow_new: bool) -> R<String> {
    let mut toks: Vec<Option<String>> = vec![];
    for st in sts {
        for t in lex_spec(&pp_statement(st))? {
            match t {
                Tok::Open => toks.push(Some("(".to_string())),
                Tok::Close => toks.push(Some(")".to_string())),
                Tok::Num(s) => toks.push(Some(s)),
                Tok::Name(n) => match reserved_bin(&n) {
                    Some(r) => toks.push(Some(r.to_string())),
                    None => toks.push(Some(d.code(&n, allow_new)?)),
                },
                Tok::Chr(c) => {
                    let bc = d.code("𝕔", allow_new)?;
                    toks.extend([Some("(".to_string()), Some(bc), Some(int_numeral_text(c as u64)), Some(")".to_string())]);
                }
                Tok::Str(s) => text_toks(&s.chars().map(|c| c as u32).collect::<Vec<_>>(), d, allow_new, &mut toks)?,
                Tok::Points(ks) => text_toks(&ks, d, allow_new, &mut toks)?,
                Tok::Nl => {}
            }
        }
        toks.push(None);
    }
    Ok(render_toks(&toks))
}

/// a text in the binary notation: the list of its characters
fn text_toks(ks: &[u32], d: &mut Doc1, allow_new: bool, toks: &mut Vec<Option<String>>) -> R<()> {
    let (bcons, bchr, bnil) = (d.code("∷", allow_new)?, d.code("𝕔", allow_new)?, d.code("⊘", allow_new)?);
    for k in ks {
        toks.extend(["(", &bcons, "(", &bchr, &int_numeral_text(*k as u64), ")"].map(|x| Some(x.to_string())));
    }
    toks.push(Some(bnil));
    toks.extend(ks.iter().map(|_| Some(")".to_string())));
    Ok(())
}

// ---------------------------------------------------------------- files: default notation by extension, `@bin` `@spec` `@hum` section headers
pub fn split_sections(text: &str, def: &str) -> Vec<(String, String)> {
    let mut mode = def.to_string();
    let mut cur: Vec<&str> = vec![];
    let mut acc: Vec<(String, String)> = vec![];
    for ln in text.split('\n') {
        let s = strip(ln);
        if s == "@bin" || s == "@spec" || s == "@hum" {
            if !cur.is_empty() {
                acc.push((mode.clone(), cur.join("\n")));
            }
            cur.clear();
            mode = s[1..].to_string();
        } else {
            cur.push(ln);
        }
    }
    if !cur.is_empty() {
        acc.push((mode, cur.join("\n")));
    }
    acc
}

pub fn default_notation(path: &str) -> &'static str {
    if path.ends_with(".bin.imo") {
        "bin"
    } else if path.ends_with(".hum.imo") {
        "hum"
    } else {
        "spec"
    }
}
