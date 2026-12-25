//! hum.rs -- the HUMAN notation of i-1 and doc 2 (counterpart of pymo/hum.py).
//!
//! doc 2 line   <hum symbol> := <rhs> | <rhs> | ...  ; <role>          (⍝ starts a comment)
//!     rhs   a spec symbol, or a bin symbol (a numeral such as 11, or .B.)
//!     role  class | value | literal | infixl P | infixr P | infix P | prefix P
//!     several rhs  = an overload set; the checker picks one by the classes of the arguments.
//!
//! human statements (one per logical line)
//!     name in Class := expr                      declaration + definition
//!     name in Class := sym "name"                a FREE PARAMETER of the project (docs/predicates.md §2): it occupies the name
//!     name in Class := unknown "name"            a PLACEHOLDER: the program compiles, demanding name fails with  name unknown
//!     name(x, y) in A -> B -> C := expr          parameters take their classes from the declaration
//!     A subseteq B                               fact (⊆ A B)
//! human terms
//!     1, 12, 3.25   "text"  'c'   f(a, b)   a + b   a - b   -a   a * b   a / b   a == b   a geq b   (e in Class)
//!     x in Class |-> body                        lambda (binder classes are mandatory)
//!     f "text"                                   f("text"): a name in front of a string literal is applied to it
//!     [{(sym "x") in Class, ...}] statement      EMBEDDED declaration: x is a free parameter in this statement and nowhere else
use crate::base::*;
use crate::bigint::Int;
use crate::layers::{is_bin_sym, Doc1};
use crate::syntax::*;
use std::cell::RefCell;
use std::collections::{BTreeMap, HashMap, HashSet};

// ---------------------------------------------------------------- doc 2
#[derive(Clone, Debug)]
pub struct Entry {
    pub hum: String,
    pub rhs: Vec<String>,
    pub role: String,
    pub prec: Option<i64>,
}

#[derive(Clone)]
pub struct Doc2 {
    pub entries: Vec<Entry>,
    by_hum: HashMap<String, Vec<usize>>,
}

impl Doc2 {
    fn make(entries: Vec<Entry>) -> Doc2 {
        let mut by_hum: HashMap<String, Vec<usize>> = HashMap::new();
        for (i, e) in entries.iter().enumerate() {
            by_hum.entry(e.hum.clone()).or_default().push(i);
        }
        Doc2 { entries, by_hum }
    }

    pub fn parse(text: &str) -> R<Doc2> {
        let mut es = vec![];
        for ln0 in text.split('\n') {
            let ln1 = strip(ln0);
            if ln1.is_empty() || ln1.starts_with('⍝') {
                continue;
            }
            let ln = ln1.split(" ⍝ ").next().unwrap_or("");
            let (hd, rest) = match ln.split_once(" := ") {
                Some(p) => p,
                None => return parse_err(format!("doc2: bad line {}", py_repr(ln))),
            };
            let (rhs, role): (&str, Vec<&str>) = match rest.rsplit_once(" ; ") {
                Some((a, b)) => (a, b.split_whitespace().collect()),
                None => ("", rest.split_whitespace().collect()),
            };
            if role.is_empty() {
                return parse_err("Prelude.head: empty list");
            }
            es.push(Entry {
                hum: strip(hd).to_string(),
                rhs: rhs.split(" | ").map(|x| strip(x).to_string()).collect(),
                role: role[0].to_string(),
                prec: role.get(1).and_then(|p| p.parse::<i64>().ok()),
            });
        }
        Ok(Doc2::make(es))
    }

    /// the first entry for a human symbol that has one of the roles
    pub fn find(&self, hum: &str, roles: &[&str]) -> Option<&Entry> {
        self.by_hum.get(hum)?.iter().map(|&i| &self.entries[i]).find(|e| roles.contains(&e.role.as_str()))
    }

    /// key -> [spec symbols]  (bin-literal right-hand sides are handled by the reader, not listed here)
    pub fn overload_table(&self) -> BTreeMap<String, Vec<String>> {
        let mut m = BTreeMap::new();
        for e in &self.entries {
            if matches!(e.role.as_str(), "class" | "literal" | "syntax") {
                continue;
            }
            let key = if e.role == "prefix" { format!("hum:prefix {}", e.hum) } else { format!("hum:{}", e.hum) };
            let v: Vec<String> = e.rhs.iter().filter(|x| !(!x.is_empty() && x.chars().all(|c| c == '0' || c == '1' || c == '.'))).cloned().collect();
            m.insert(key, v);
        }
        m
    }

    /// a bin symbol on the right of doc 2 means the spec symbol that doc 1 gives that code to
    pub fn remap(&self, d1: &Doc1) -> Doc2 {
        let es = self
            .entries
            .iter()
            .map(|e| {
                let mut e = e.clone();
                e.rhs = e.rhs.iter().map(|x| if is_bin_sym(x) { d1.b2s.get(x).cloned().unwrap_or_else(|| x.clone()) } else { x.clone() }).collect();
                e
            })
            .collect();
        Doc2::make(es)
    }
}

// ---------------------------------------------------------------- lexer
#[derive(Clone, PartialEq, Debug)]
pub enum HTok {
    Num(String),
    Str(String),
    /// a string literal with a surrogate in it
    Points(Vec<u32>),
    Chr(u32),
    Id(String),
    Op(String),
}

pub fn show_tok(t: &HTok) -> String {
    match t {
        HTok::Num(s) => format!("('NUM', {})", py_repr(s)),
        HTok::Str(s) => format!("('STR', {})", py_repr(s)),
        HTok::Points(_) => "('STR', …)".to_string(),
        HTok::Chr(c) => format!("('CHR', {})", c),
        HTok::Id(s) => format!("('ID', {})", py_repr(s)),
        HTok::Op(s) => format!("('OP', {})", py_repr(s)),
    }
}

fn is_ascii_letter(c: char) -> bool {
    c.is_ascii_alphabetic()
}

/// the body of a quoted literal: any character but the quote and the backslash, or a backslash and any character but a newline;
/// returns (body with its backslashes, index after the closing quote)
fn quoted(cs: &[char], start: usize, q: char) -> Option<(String, usize)> {
    let mut body = String::new();
    let mut i = start;
    while i < cs.len() {
        let x = cs[i];
        if x == q {
            return Some((body, i + 1));
        } else if x == '\\' {
            match cs.get(i + 1) {
                Some(&y) if y != '\n' => {
                    body.push('\\');
                    body.push(y);
                    i += 2;
                }
                _ => return None,
            }
        } else {
            body.push(x);
            i += 1;
        }
    }
    None
}

/// the code points of the body of a literal; \u{D800} is a code point by its number (the only way to write a surrogate)
fn unescape(s: &str) -> Vec<u32> {
    let cs: Vec<char> = s.chars().collect();
    let mut out = vec![];
    let mut i = 0;
    while i < cs.len() {
        if cs[i] == '\\' && i + 1 < cs.len() {
            let (k, n) = escaped(&cs[i + 1..]);
            out.push(k);
            i += 1 + n;
        } else {
            out.push(cs[i] as u32);
            i += 1;
        }
    }
    out
}

const TOKENS: [&str; 13] = ["|->", "/!=", ":=", "->", "==", "/=", "!=", "!?", "?!", "<=", ">=", "++", "||"];

pub fn lex_hum(line0: &str) -> R<Vec<HTok>> {
    let cs: Vec<char> = line0.trim_end_matches(|c: char| c.is_whitespace()).chars().collect();
    let mut i = 0;
    let mut out = vec![];
    loop {
        while i < cs.len() && cs[i].is_whitespace() {
            i += 1;
        }
        if i >= cs.len() {
            return Ok(out);
        }
        let c = cs[i];
        if c.is_ascii_digit() {
            let mut j = i;
            while j < cs.len() && cs[j].is_ascii_digit() {
                j += 1;
            }
            let ip: String = cs[i..j].iter().collect();
            if j + 1 < cs.len() && cs[j] == '.' && cs[j + 1].is_ascii_digit() {
                let mut k = j + 1;
                while k < cs.len() && cs[k].is_ascii_digit() {
                    k += 1;
                }
                let fp: String = cs[j + 1..k].iter().collect();
                out.push(HTok::Num(format!("{}.{}", ip, fp)));
                i = k;
            } else {
                out.push(HTok::Num(ip));
                i = j;
            }
            continue;
        }
        if c == '"' {
            if let Some((body, next)) = quoted(&cs, i + 1, '"') {
                let ks = unescape(&body);
                out.push(match ks.iter().map(|k| char::from_u32(*k)).collect::<Option<String>>() {
                    Some(s) => HTok::Str(s),
                    None => HTok::Points(ks),
                });
                i = next;
                continue;
            }
        }
        if c == '\'' {
            if let Some((body, next)) = quoted(&cs, i + 1, '\'') {
                let u = unescape(&body);
                if u.len() <= 1 {
                    out.push(HTok::Chr(u.first().copied().unwrap_or(NO_CHAR)));
                    i = next;
                    continue;
                }
            }
        }
        if c == '\\' {
            let mut j = i + 1;
            while j < cs.len() && is_ascii_letter(cs[j]) {
                j += 1;
            }
            if j > i + 1 {
                let nm: String = cs[i + 1..j].iter().collect();
                out.push(HTok::Id(format!("\\{}", nm)));
                i = j;
                continue;
            }
        }
        if is_ascii_letter(c) || c == '_' {
            let mut j = i;
            while j < cs.len() && (is_ascii_letter(cs[j]) || cs[j] == '_' || cs[j].is_ascii_digit()) {
                j += 1;
            }
            out.push(HTok::Id(cs[i..j].iter().collect()));
            i = j;
            continue;
        }
        let rest: String = cs[i..cs.len().min(i + 3)].iter().collect();
        // maximal munch: the longest token first (docs/spec §16.3)
        if let Some(op) = TOKENS.iter().find(|op| rest.starts_with(**op)) {
            if *op == "?!" {
                return parse_err("human notation: ?! is reserved; the assertion of a forgotten value is written  !(?x)");
            }
            out.push(HTok::Op(op.to_string()));
            i += op.chars().count();
            continue;
        }
        if "-+*/^(),[]{}|?!<>.=".contains(c) {
            out.push(HTok::Op(c.to_string()));
            i += 1;
            continue;
        }
        let take: String = cs[i..cs.len().min(i + 12)].iter().collect();
        return parse_err(format!("human notation: cannot read {}", py_repr(&take)));
    }
}

/// a line up to its comment (`--` outside a literal), and the brackets that it opens less those that it closes
fn without_comment(ln: &str) -> (&str, i64) {
    let b = ln.as_bytes();
    let (mut i, mut depth) = (0, 0);
    while i < b.len() {
        match b[i] {
            q @ (b'"' | b'\'') => {
                let mut j = i + 1;
                while j < b.len() && b[j] != q {
                    j += if b[j] == b'\\' { 2 } else { 1 };
                }
                if j < b.len() {
                    i = j;
                }
            }
            b'-' if b.get(i + 1) == Some(&b'-') => return (&ln[..i], depth),
            b'(' | b'[' | b'{' => depth += 1,
            b')' | b']' | b'}' => depth -= 1,
            _ => {}
        }
        i += 1;
    }
    (ln, depth)
}

/// a logical line ends at a newline outside parentheses; `--` starts a comment
pub fn hum_logical_lines(text: &str) -> Vec<String> {
    let mut out = vec![];
    let mut cur = String::new();
    let mut depth: i64 = 0;
    for ln0 in text.split('\n') {
        let (ln, opened) = without_comment(ln0);
        cur.push(' ');
        cur.push_str(ln);
        depth += opened;
        if depth <= 0 {
            let s = strip(&cur).to_string();
            if !s.is_empty() {
                out.push(s);
            }
            cur.clear();
            depth = 0;
        }
    }
    let s = strip(&cur).to_string();
    if !s.is_empty() {
        out.push(s);
    }
    out
}

// ---------------------------------------------------------------- parser
#[derive(Clone)]
pub struct Hum {
    pub doc: Doc2,
    infix: HashMap<String, (i64, String)>,
    prefix: HashMap<String, i64>,
    /// the classes that the program itself declares
    classes: RefCell<HashSet<String>>,
}

pub fn mk_hum(d: Doc2) -> Hum {
    let mut infix = HashMap::new();
    let mut prefix = HashMap::new();
    for e in &d.entries {
        if matches!(e.role.as_str(), "infixl" | "infixr" | "infix") {
            infix.insert(e.hum.clone(), (e.prec.unwrap_or(0), e.role.clone()));
        }
        if e.role == "prefix" {
            prefix.insert(e.hum.clone(), e.prec.unwrap_or(0));
        }
    }
    Hum { doc: d, infix, prefix, classes: RefCell::new(HashSet::new()) }
}

fn oob<T>() -> R<T> {
    parse_err("list index out of range")
}

/// the names that a term is read under.  A name that a declaration or a set-builder makes a symbol, not a value, is in it twice: as x and as ?x
type Scope = HashSet<String>;

/// the scope with one more variable
fn with_value(scope: &Scope, x: &str) -> Scope {
    let mut sc = scope.clone();
    sc.insert(x.to_string());
    sc.remove(&format!("?{}", x));
    sc
}

/// … with one more symbol
fn with_symbol(scope: &Scope, x: &str) -> Scope {
    let mut sc = scope.clone();
    sc.insert(x.to_string());
    sc.insert(format!("?{}", x));
    sc
}

/// does x have a value here?  Then  x |-> e  is an entry of a mapping with the key x, not a function
fn has_value(scope: &Scope, x: &str) -> bool {
    scope.contains(x) && !scope.contains(&format!("?{}", x))
}


// classes
fn class_atom<'a>(h: &Hum, ts: &'a [HTok], scope: &Scope) -> R<(Ty, &'a [HTok])> {
    match ts.first() {
        Some(HTok::Op(o)) if o == "(" => match class_in(h, &ts[1..], scope) {
            Ok((c, r)) if r.first().map_or(false, |t| is_op(t, ")")) => Ok((c, &r[1..])),
            _ => set_label(h, ts, scope),
        },
        Some(HTok::Op(o)) if o == "{" || o == "[" => set_label(h, ts, scope),
        Some(HTok::Id(n)) if scope.contains(n) => set_label(h, ts, scope),
        Some(HTok::Id(n)) => match h.doc.find(n, &["class"]) {
            None if h.classes.borrow().contains(n) => match ts.get(1) {
                Some(HTok::Op(o)) if o == "(" => {
                    let (args, rest) = class_args(h, n, &ts[2..])?;
                    Ok((Ty::K(n.clone(), args), rest))
                }
                _ => Ok((Ty::K(n.clone(), vec![]), &ts[1..])),
            },
            None => set_label(h, ts, scope),
            Some(e) => {
                let applied = matches!(ts.get(1), Some(HTok::Op(o)) if o == "(");
                // Poly alone is the class ℚ[i][x], Poly(C) the polynomials over C
                let name = if applied { e.rhs[e.rhs.len() - 1].clone() } else { e.rhs[0].clone() };
                if is_class_var(&name) {
                    return Ok((Ty::V(name), &ts[1..]));
                }
                match ts.get(1) {
                    Some(HTok::Op(o)) if o == "(" => {
                        let (args, rest) = class_args(h, &name, &ts[2..])?;
                        Ok((Ty::K(name, args), rest))
                    }
                    _ => Ok((Ty::K(name, vec![]), &ts[1..])),
                }
            }
        },
        Some(t) => parse_err(format!("class expected, found {}", show_tok(t))),
        None => oob(),
    }
}

/// a set in the place of a class
fn set_label<'a>(h: &Hum, ts: &'a [HTok], scope: &Scope) -> R<(Ty, &'a [HTok])> {
    let (s, r) = atom(h, ts, scope)?;
    Ok((label_class(&source_text(&ts[..ts.len() - r.len()]), s), r))
}

fn class_args<'a>(h: &Hum, name: &str, ts: &'a [HTok]) -> R<(Vec<Ty>, &'a [HTok])> {
    let mut out: Vec<Ty> = vec![];
    let mut r = ts;
    loop {
        let r1 = match r.first() {
            Some(HTok::Num(_)) => {
                let (n, r1) = static_sum(r)?;
                if n.is_neg() {
                    return parse_err("a static parameter is a natural number, or a list of integers");
                }
                match out.first() {
                    // GF(p, n) with a degree n: the default modulus
                    Some(Ty::K(p, _)) if name == "GF" && out.len() == 1 => {
                        let p = numeral_value(p);
                        out.push(Ty::K(list_code(&default_modulus(p, n.to_i64())?), vec![]));
                    }
                    _ => out.push(Ty::K(big_numeral_text(&n), vec![])),
                }
                r1
            }
            Some(HTok::Op(o)) if o == "[" => {
                let mut items = vec![];
                let mut q = &r[1..];
                if q.first().map_or(false, |t| is_op(t, "]")) {
                    q = &q[1..];
                } else {
                    loop {
                        let (n, q1) = static_sum(q)?;
                        items.push(n);
                        match q1.first() {
                            Some(t) if is_op(t, ",") => q = &q1[1..],
                            Some(t) if is_op(t, "]") => {
                                q = &q1[1..];
                                break;
                            }
                            _ => return parse_err("a static parameter is a number or a list of numbers that are written out"),
                        }
                    }
                }
                if let (Some(Ty::K(p, _)), true) = (out.first(), name == "GF") {
                    // a polynomial over Zmod(p): the coefficients reduced, no zero at the end
                    if let Some(p) = numeral_value(p) {
                        let p = Int::from_i64(p.max(1));
                        items = items.iter().map(|x| x.divrem(&p).1).map(|x| if x.is_neg() { x.add(&p) } else { x }).collect();
                        while items.last().map_or(false, |x| x.is_zero()) {
                            items.pop();
                        }
                    }
                }
                out.push(Ty::K(list_code(&items), vec![]));
                q
            }
            _ => {
                let (a, r1) = class_expr(h, r)?;
                out.push(a);
                r1
            }
        };
        match r1.first() {
            Some(HTok::Op(o)) if o == "," => r = &r1[1..],
            Some(HTok::Op(o)) if o == ")" => return Ok((out, &r1[1..])),
            None => return oob(),
            _ => return parse_err("missing ) in class"),
        }
    }
}

// static parameters of classes (docs/spec Definition 14.10): numbers, their sums, differences, products and powers, computed by the reader
fn static_sum<'a>(ts: &'a [HTok]) -> R<(Int, &'a [HTok])> {
    let neg = ts.first().map_or(false, |t| is_op(t, "-"));
    let (mut n, mut r) = static_product(if neg { &ts[1..] } else { ts })?;
    if neg {
        n = Int::from_i64(0).sub(&n);
    }
    while let Some(HTok::Op(o)) = r.first() {
        let plus = o == "+";
        if !plus && o != "-" {
            break;
        }
        let (m, r1) = static_product(&r[1..])?;
        n = if plus { n.add(&m) } else { n.sub(&m) };
        r = r1;
    }
    Ok((n, r))
}

fn static_product<'a>(ts: &'a [HTok]) -> R<(Int, &'a [HTok])> {
    let (mut n, mut r) = static_power(ts)?;
    while r.first().map_or(false, |t| is_op(t, "*")) {
        let (m, r1) = static_power(&r[1..])?;
        n = n.mul(&m);
        r = r1;
    }
    Ok((n, r))
}

fn static_power<'a>(ts: &'a [HTok]) -> R<(Int, &'a [HTok])> {
    match ts.first() {
        Some(HTok::Num(s)) if !s.contains('.') => {
            let n = Int::parse_dec(s);
            if ts.get(1).map_or(false, |t| is_op(t, "^")) {
                let (k, r) = static_power(&ts[2..])?;
                let k = k.to_i64().filter(|k| *k <= 100_000).ok_or_else(|| Err::Parse("the exponent in a static parameter is too large".to_string()))?;
                let mut p = Int::from_i64(1);
                for _ in 0..k {
                    p = p.mul(&n);
                }
                return Ok((p, r));
            }
            Ok((n, &ts[1..]))
        }
        _ => parse_err("a static parameter is a number or a list of numbers that are written out"),
    }
}

/// the small number that a numeral of base i − 1 writes, if it is one
fn numeral_value(s: &str) -> Option<i64> {
    let ds: Vec<u8> = s.chars().rev().map(|c| (c == '1') as u8).collect();
    match val_digits_small(&ds) {
        Some((a, 0)) if a >= 0 => Some(a),
        _ => None,
    }
}

/// the code of a list of natural numbers: the blocks pf(w) of their codes, one after the other (docs/spec Definition 2.8)
fn list_code(ns: &[Int]) -> String {
    if ns.is_empty() {
        return "0".to_string();
    }
    ns.iter()
        .map(|n| {
            let w = big_numeral_text(n);
            let l = format!("{:b}", w.len() + 1);
            format!("{}0{}{}", "1".repeat(l.len() - 1), &l[1..], w)
        })
        .collect()
}

/// the default modulus of GF(p, n): the first monic primitive polynomial of degree n in the order of the number Σ aⱼ pʲ of its coefficients
/// (docs/spec Example 14.13 (iv))
fn default_modulus(p: Option<i64>, n: Option<i64>) -> R<Vec<Int>> {
    let (p, n) = match (p, n) {
        (Some(p), Some(n)) if p >= 2 && n >= 1 && (p as f64).powi(n as i32) <= 1e12 => (p as u64, n as usize),
        _ => return parse_err("GF(p, n) finds its modulus for a prime p and a degree n with p^n up to 10^12; else write the polynomial, lowest degree first"),
    };
    if (2..).take_while(|d| d * d <= p).any(|d| p % d == 0) {
        return parse_err(format!("GF({}, {}): {} is not a prime", p, n, p));
    }
    let order = p.pow(n as u32) - 1;
    let mut primes = vec![];
    let mut m = order;
    let mut d = 2;
    while d * d <= m {
        if m % d == 0 {
            primes.push(d);
            while m % d == 0 {
                m /= d;
            }
        }
        d += 1;
    }
    if m > 1 {
        primes.push(m);
    }
    let mul = |a: &[u64], b: &[u64], f: &[u64]| -> Vec<u64> {
        let mut c = vec![0u128; 2 * n - 1];
        for (i, x) in a.iter().enumerate() {
            for (j, y) in b.iter().enumerate() {
                c[i + j] = (c[i + j] + *x as u128 * *y as u128) % p as u128;
            }
        }
        for k in (n..2 * n - 1).rev() {
            let t = c[k];
            for j in 0..n {
                c[k - n + j] = (c[k - n + j] + t * ((p - f[j]) % p) as u128) % p as u128;
            }
        }
        c[..n].iter().map(|x| *x as u64).collect()
    };
    let one: Vec<u64> = (0..n).map(|j| (j == 0) as u64).collect();
    for j in 1..=order {
        let f: Vec<u64> = (0..n).scan(j, |q, _| { let r = *q % p; *q /= p; Some(r) }).collect();
        let x: Vec<u64> = if n == 1 { vec![(p - f[0]) % p] } else { (0..n).map(|j| (j == 1) as u64).collect() };
        let power = |mut e: u64| {
            let (mut r, mut b) = (one.clone(), x.clone());
            while e > 0 {
                if e & 1 == 1 {
                    r = mul(&r, &b, &f);
                }
                b = mul(&b, &b, &f);
                e >>= 1;
            }
            r
        };
        if f[0] != 0 && power(order) == one && primes.iter().all(|q| power(order / q) != one) {
            return Ok(f.iter().map(|x| Int::from_u64(*x)).chain(std::iter::once(Int::from_i64(1))).collect());
        }
    }
    parse_err(format!("GF({}, {}): no primitive polynomial was found", p, n))
}

pub fn class_expr<'a>(h: &Hum, ts: &'a [HTok]) -> R<(Ty, &'a [HTok])> {
    class_in(h, ts, &Scope::new())
}

/// a class where the names of the scope are values
fn class_in<'a>(h: &Hum, ts: &'a [HTok], scope: &Scope) -> R<(Ty, &'a [HTok])> {
    let (l, r) = class_atom(h, ts, scope)?;
    match r.first() {
        Some(HTok::Op(o)) if o == "->" => {
            let (rt, r2) = class_in(h, &r[1..], scope)?;
            Ok((Ty::K("→".to_string(), vec![l, rt]), r2))
        }
        _ => Ok((l, r)),
    }
}

// terms
fn number(text: &str) -> Term {
    match text.split_once('.') {
        None => Term::Num(big_numeral_text(&Int::parse_dec(text))),
        Some((a, b)) => {
            let digits = format!("{}{}", a, b);
            let den = Int::pow_small(10, b.chars().count() as u32);
            app(
                "hum:/",
                vec![Term::Num(big_numeral_text(&Int::parse_dec(&digits))), Term::Num(big_numeral_text(&den))],
            )
        }
    }
}

fn is_op(t: &HTok, o: &str) -> bool {
    matches!(t, HTok::Op(x) if x == o)
}

fn atom<'a>(h: &Hum, ts: &'a [HTok], scope: &Scope) -> R<(Term, &'a [HTok])> {
    let starts_paren = |r: &[HTok]| r.first().map_or(false, |t| is_op(t, "("));
    match ts.first() {
        None => oob(),
        Some(HTok::Num(s)) => Ok((number(s), &ts[1..])),
        Some(HTok::Str(s)) => Ok((Term::Str(s.clone()), &ts[1..])),
        Some(HTok::Points(ks)) => Ok((ks.iter().rev().fold(var("hum:nil"), |e, k| app("hum:cons", vec![Term::Chr(*k), e])), &ts[1..])),
        Some(HTok::Chr(c)) => Ok((Term::Chr(*c), &ts[1..])),
        Some(HTok::Op(o)) if o == "[" => {
            let r0 = &ts[1..];
            let (items, r1) = if r0.first().map_or(false, |t| is_op(t, "]")) {
                (vec![], r0)
            } else {
                list_items(h, r0, scope)?
            };
            match r1.first() {
                Some(t) if is_op(t, "]") => {
                    let mut e = var("hum:nil");
                    for a in items.into_iter().rev() {
                        e = app("hum:cons", vec![a, e]);
                    }
                    Ok((e, &r1[1..]))
                }
                None => oob(),
                _ => parse_err("missing ] in list"),
            }
        }
        Some(HTok::Op(o)) if o == "{" => braces(h, &ts[1..], scope),
        Some(HTok::Op(o)) if o == "(" => {
            let (e, r1) = hum_expr(h, &ts[1..], 0, scope)?;
            match r1.first() {
                Some(t) if is_op(t, ")") => Ok((e, &r1[1..])),
                None => oob(),
                _ => parse_err("missing )"),
            }
        }
        Some(HTok::Id(name)) => {
            let r = &ts[1..];
            if !scope.contains(name) && !starts_paren(r) {
                if let Some(lit) = h.doc.find(name, &["literal"]) {
                    return Ok((Term::Num(lit.rhs[0].clone()), r));
                }
            }
            let hd = if scope.contains(name) || h.doc.find(name, &["value"]).is_none() { var(name) } else { var(&format!("hum:{}", name)) };
            match r.first() {
                // sym "x", unknown "x": a name applied to the literal after it
                Some(HTok::Str(s)) => Ok((Term::App(Box::new(hd), vec![Term::Str(s.clone())]), &r[1..])),
                Some(t) if is_op(t, "(") => {
                    if r.get(1).map_or(false, |t| is_op(t, ")")) {
                        return Ok((Term::App(Box::new(hd), vec![]), &r[2..]));
                    }
                    let (args, r2) = call_args(h, &r[1..], scope)?;
                    Ok((Term::App(Box::new(hd), args), r2))
                }
                _ => Ok((hd, r)),
            }
        }
        Some(t) => parse_err(format!("unexpected {}", show_tok(t))),
    }
}

/// the text of a run of tokens, as it is printed in a set-builder that is given by a guard
fn source_text(ts: &[HTok]) -> String {
    let mut out = String::new();
    let mut tight = true; // no blank in front of the next token
    for (i, t) in ts.iter().enumerate() {
        let s = match t {
            HTok::Str(s) => pp_term(&Term::Str(s.clone())),
            HTok::Points(ks) => format!("\"{}\"", ks.iter().map(|k| char_text('"', *k)).collect::<String>()),
            HTok::Chr(c) => format!("'{}'", char_text('\'', *c)),
            _ => tok_text(t),
        };
        let word = |t: &HTok| !matches!(t, HTok::Op(_));
        let call = s == "(" && i > 0 && word(&ts[i - 1]);
        let closing = matches!(s.as_str(), ")" | "]" | "}" | "," | "^") && !word(t);
        if !(tight || call || closing) {
            out.push(' ');
        }
        out.push_str(&s);
        tight = !word(t) && matches!(s.as_str(), "(" | "[" | "{" | "^" | "?" | "!" | "!?");
    }
    out
}

/// what stands after  in : a class, or a set (the label of the class of its elements with its guard, docs/spec Definition 7.1)
enum Label {
    Class(Ty),
    Set(String, Term),
}

impl Label {
    fn of(self, e: Term) -> Term {
        match self {
            Label::Class(c) => Term::Asc(Box::new(e), c),
            Label::Set(text, s) => app("hum:label", vec![Term::Str(text), s, e]),
        }
    }
}

fn as_label(c: Ty) -> Label {
    match label_set(&c) {
        Some(s) => Label::Set(label_text(&c), s),
        None => Label::Class(c),
    }
}

fn label<'a>(h: &Hum, ts: &'a [HTok], scope: &Scope) -> R<(Label, &'a [HTok])> {
    let (c, r) = class_in(h, ts, scope)?;
    Ok((as_label(c), r))
}

/// forall x in S within b . φ,  exists x in S . φ : the quantifiers over a set, a list or a class, with a binder (§16.4)
fn quantifier<'a>(h: &Hum, q: &str, ts: &'a [HTok], scope: &Scope) -> R<(Term, &'a [HTok])> {
    let name = match &ts[0] {
        HTok::Id(n) => n.clone(),
        _ => unreachable!(),
    };
    let (l, mut r) = label(h, &ts[2..], scope)?;
    let mut args = vec![];
    if matches!(r.first(), Some(HTok::Id(w)) if w == "within") {
        let (b, r1) = hum_expr(h, &r[1..], 0, scope)?;
        args.push(b);
        r = r1;
    }
    if !r.first().map_or(false, |t| is_op(t, ".")) {
        return parse_err(format!("write  {} {} in <set or class> . statement", q, name));
    }
    let (body, r2) = hum_expr(h, &r[1..], 0, &with_value(scope, &name))?;
    let (cls, dom) = match l {
        Label::Class(c) => (Some(c.clone()), Term::Asc(Box::new(var("everyᴷ")), Ty::K("Dset".to_string(), vec![c]))),
        Label::Set(_, s) => (None, s),
    };
    let mut all = vec![Term::Lam(vec![(name, cls)], Box::new(body)), dom];
    all.append(&mut args);
    Ok((app(&format!("hum:{}", q), all), r2))
}

/// { x in D | φ }, the x of D at which the statement φ is true, is  [{(sym "x") in D}] setb(x, φ);  { a, b, … }  is  enum([a, b, …])
fn braces<'a>(h: &Hum, ts: &'a [HTok], scope: &Scope) -> R<(Term, &'a [HTok])> {
    let is = |r: &[HTok], o: &str| r.first().map_or(false, |t| is_op(t, o));
    if let (Some(HTok::Id(name)), Some(HTok::Id(w))) = (ts.first(), ts.get(1)) {
        if w == "in" {
            let (c, r) = class_in(h, &ts[2..], scope)?;
            if !is(r, "|") {
                return parse_err(format!(
                    "write  {{ {} in <Class> | statement }}  for a set,  [{{(sym \"{}\") in <Class>}}] statement  for an embedded declaration",
                    name, name
                ));
            }
            let (body, r2) = hum_expr(h, &r[1..], 0, &with_symbol(scope, &name))?;
            if !is(r2, "}") {
                return parse_err("missing } in a set");
            }
            let n = r.len() - r2.len();
            let set = app("hum:setb", vec![var(name), body, Term::Str(source_text(&r[1..n]))]);
            return Ok((Term::Embed(vec![(name.clone(), c)], Box::new(set)), &r2[1..]));
        }
    }
    let (items, r) = if ts.is_empty() || is(ts, "}") { (vec![], ts) } else { list_items(h, ts, scope)? };
    if !is(r, "}") {
        return parse_err("missing } in a set");
    }
    let maplets = items.iter().filter(|a| matches!(a, Term::App(f, _) if **f == var("hum:maplet"))).count();
    if maplets > 0 && maplets < items.len() {
        return parse_err("a mapping lists maplets  a |-> b  only, a set lists elements only");
    }
    let mut e = var("hum:nil");
    for a in items.into_iter().rev() {
        e = app("hum:cons", vec![a, e]);
    }
    Ok((app(if maplets > 0 { "hum:mapping" } else { "hum:enum" }, vec![e]), &r[1..]))
}

fn list_items<'a>(h: &Hum, ts: &'a [HTok], scope: &Scope) -> R<(Vec<Term>, &'a [HTok])> {
    let mut out = vec![];
    let mut r = ts;
    loop {
        let (a, r1) = hum_expr(h, r, 0, scope)?;
        out.push(a);
        match r1.first() {
            Some(t) if is_op(t, ",") => r = &r1[1..],
            _ => return Ok((out, r1)),
        }
    }
}

fn call_args<'a>(h: &Hum, ts: &'a [HTok], scope: &Scope) -> R<(Vec<Term>, &'a [HTok])> {
    let mut out = vec![];
    let mut r = ts;
    loop {
        let (a, r1) = hum_expr(h, r, 0, scope)?;
        out.push(a);
        match r1.first() {
            Some(t) if is_op(t, ",") => r = &r1[1..],
            Some(t) if is_op(t, ")") => return Ok((out, &r1[1..])),
            None => return oob(),
            _ => return parse_err("missing ) in call"),
        }
    }
}

fn op_key(t: &HTok) -> Option<&str> {
    match t {
        HTok::Op(o) | HTok::Id(o) => Some(o),
        _ => None,
    }
}

/// [{(sym "x") in D, sym "y", …}] φ: a binder in front of a statement, as far to the right as a λ reaches.  Its operand is a syntactic
/// list of names, each the expression of an independent declaration; a name without a class has the universal domain Code.
fn embedded<'a>(h: &Hum, ts: &'a [HTok], scope: &Scope) -> R<(Term, &'a [HTok])> {
    fn name_at(ts: &[HTok]) -> R<(String, &[HTok])> {
        match (ts.first(), ts.get(1)) {
            (Some(HTok::Id(s)), Some(HTok::Str(n))) if s == "sym" => Ok((n.clone(), &ts[2..])),
            _ => parse_err("an embedded declaration lists names: [{(sym \"x\") in D, sym \"y\"}] statement"),
        }
    }
    let mut names: Vec<(String, Ty)> = vec![];
    let mut r = &ts[2..];
    loop {
        if r.first().map_or(false, |t| is_op(t, "(")) {
            let (n, r1) = name_at(&r[1..])?;
            if !(r1.first().map_or(false, |t| is_op(t, ")")) && matches!(r1.get(1), Some(HTok::Id(w)) if w == "in")) {
                return parse_err(format!("write  (sym \"{}\") in <Class>  in an embedded declaration", n));
            }
            let (c, r2) = class_in(h, &r1[2..], scope)?;
            names.push((n, c));
            r = r2;
        } else {
            let (n, r1) = name_at(r)?;
            names.push((n, kk("Code")));
            r = r1;
        }
        if r.first().map_or(false, |t| is_op(t, ",")) {
            r = &r[1..];
        } else {
            break;
        }
    }
    if !(r.first().map_or(false, |t| is_op(t, "}")) && r.get(1).map_or(false, |t| is_op(t, "]"))) {
        return parse_err("missing }] in an embedded declaration");
    }
    if r.len() == 2 {
        return parse_err("an embedded declaration stands in front of a statement");
    }
    let sc = names.iter().fold(scope.clone(), |sc, (n, _)| with_symbol(&sc, n));
    let (body, r2) = hum_expr(h, &r[2..], 0, &sc)?;
    Ok((Term::Embed(names, Box::new(body)), r2))
}

pub fn hum_expr<'a>(h: &Hum, ts: &'a [HTok], minprec: i64, scope: &Scope) -> R<(Term, &'a [HTok])> {
    if ts.is_empty() {
        return oob();
    }
    if is_op(&ts[0], "[") && ts.get(1).map_or(false, |t| is_op(t, "{")) {
        // a declaration when a name  sym "x"  follows, else a list of sets
        let j = if ts.get(2).map_or(false, |t| is_op(t, "(")) { 3 } else { 2 };
        if let (Some(HTok::Id(s)), Some(HTok::Str(_))) = (ts.get(j), ts.get(j + 1)) {
            if s == "sym" {
                return embedded(h, ts, scope);
            }
        }
    }
    // lambda:  x in Class |-> body
    if let (HTok::Id(name), Some(HTok::Id(w))) = (&ts[0], ts.get(1)) {
        if (name == "forall" || name == "exists") && matches!(ts.get(2), Some(HTok::Id(v)) if v == "in") && !scope.contains(name) {
            return quantifier(h, name, &ts[1..], scope);
        }
        if w == "in" {
            let (c, r1) = class_in(h, &ts[2..], scope)?;
            if r1.first().map_or(false, |t| is_op(t, "|->")) {
                if has_value(scope, name) {
                    // the name has a value here, so this is a key expression, not a binder
                    let (body, r3) = hum_expr(h, &r1[1..], 0, scope)?;
                    return Ok((app("hum:maplet", vec![as_label(c).of(var(name)), body]), r3));
                }
                let sc = with_value(scope, name);
                let (body, r3) = hum_expr(h, &r1[1..], 0, &sc)?;
                return Ok((Term::Lam(vec![(name.clone(), Some(c))], Box::new(body)), r3));
            }
        }
    }
    let t0 = &ts[0];
    let (left, r) = match op_key(t0) {
        Some(key) if h.prefix.contains_key(key) && !(matches!(t0, HTok::Id(_)) && scope.contains(key)) => {
            let (arg, r1) = hum_expr(h, &ts[1..], h.prefix[key], scope)?;
            (app(&format!("hum:prefix {}", key), vec![arg]), r1)
        }
        _ => atom(h, ts, scope)?,
    };
    let mut left = left;
    let mut r = r;
    loop {
        let step = match r.first().and_then(op_key) {
            Some(op) => match h.infix.get(op) {
                Some((prec, kind)) if *prec >= minprec => Some((op.to_string(), *prec, kind.clone())),
                _ => None,
            },
            None => None,
        };
        match step {
            Some((op, prec, kind)) => {
                let (right, r1) = hum_expr(h, &r[1..], if kind != "infixr" { prec + 1 } else { prec }, scope)?;
                left = app(&format!("hum:{}", op), vec![left, right]);
                r = r1;
            }
            None => {
                if minprec == 0 && matches!(r.first(), Some(HTok::Id(w)) if w == "in") {
                    // e in C, e in S: an ascription, below every operator
                    let (l, r1) = label(h, &r[1..], scope)?;
                    left = l.of(left);
                    r = r1;
                    continue;
                }
                if minprec == 0 && r.first().map_or(false, |t| is_op(t, "|->")) {
                    let (body, r1) = hum_expr(h, &r[1..], 0, scope)?;
                    return Ok((app("hum:maplet", vec![left, body]), r1));
                }
                return Ok((left, r));
            }
        }
    }
}

// statements
pub fn spec_name(h: &Hum, name: &str) -> String {
    match h.doc.find(name, &["value"]) {
        Some(e) if e.rhs.len() == 1 && !e.rhs[0].chars().all(|c| c == '0' || c == '1' || c == '.') => e.rhs[0].clone(),
        _ => name.to_string(),
    }
}

pub fn type_to_term(t: &Ty) -> Term {
    match t {
        Ty::V(n) => var(n),
        Ty::K(n, a) if a.is_empty() => var(n),
        Ty::K(n, a) => Term::App(Box::new(var(n)), a.iter().map(type_to_term).collect()),
        Ty::F => var("⊥"),
    }
}

fn tok_text(t: &HTok) -> String {
    match t {
        HTok::Num(s) | HTok::Str(s) | HTok::Id(s) | HTok::Op(s) => s.clone(),
        HTok::Chr(c) => char::from_u32(*c).unwrap_or('\u{fffd}').to_string(),
        HTok::Points(_) => String::new(),
    }
}

fn param_list(ts: &[HTok]) -> R<(Vec<String>, &[HTok])> {
    let mut out = vec![];
    let mut r = ts;
    loop {
        match r.first() {
            Some(t) if is_op(t, ")") => return Ok((out, &r[1..])),
            Some(t) => {
                out.push(tok_text(t));
                r = &r[1..];
                if r.first().map_or(false, |x| is_op(x, ",")) {
                    r = &r[1..];
                }
            }
            None => return oob(),
        }
    }
}

// ---------------------------------------------------------------- the declaration of a class
// data T(a, …) = K₀(A, …) | K₁(…) | …      the finite terms over the constructors (docs/spec Definition 14.3)
// class C from D := r                       the values of D with the representation r, a record of D (docs/spec Definition 7.6)
// Both are shorthand for a declaration of the class, its record, and the functions between it and what it is made of.
fn record_name(c: &str) -> String {
    format!("𝔎‹{}›", c)
}

fn chain_of(ps: &[Ty], r: Ty) -> Ty {
    ps.iter().rev().fold(r, |acc, p| Ty::K("→".to_string(), vec![p.clone(), acc]))
}

fn record_class(c: Ty) -> Ty {
    Ty::K("𝔎".to_string(), vec![c])
}

fn list_term(xs: Vec<Term>) -> Term {
    xs.into_iter().rev().fold(var("⊘"), |e, x| app("∷", vec![x, e]))
}

/// the parameters (a, b, …) of a class, renamed to the class variables
fn class_params(r: &[HTok]) -> R<(Vec<HTok>, HashMap<String, &'static str>)> {
    const NAMES: [&str; 5] = ["alpha", "beta", "gamma", "delta", "epsilon"];
    let mut m = HashMap::new();
    let mut i = 0;
    if r.first().map_or(false, |t| is_op(t, "(")) {
        i = 1;
        loop {
            match (r.get(i), r.get(i + 1)) {
                (Some(HTok::Id(a)), Some(t)) if (is_op(t, ",") || is_op(t, ")")) && m.len() < 3 && !m.contains_key(a) => {
                    m.insert(a.clone(), NAMES[m.len()]);
                    i += 2;
                    if is_op(t, ")") {
                        break;
                    }
                }
                _ => return parse_err("the parameters of a class are up to three different names:  data Bin(a) = Leaf | Node(Bin(a), a, Bin(a))"),
            }
        }
    }
    let rest = r[i..].iter().map(|t| match t {
        HTok::Id(a) => m.get(a).map_or_else(|| t.clone(), |v| HTok::Id(v.to_string())),
        _ => t.clone(),
    });
    Ok((rest.collect(), m))
}

fn mentions_class(c: &Ty, names: &HashSet<String>) -> bool {
    match c {
        Ty::K(n, a) => names.contains(n) || a.iter().any(|x| mentions_class(x, names)),
        _ => false,
    }
}

struct Data {
    name: String,
    class: Ty,
    /// the records of the class variables: the parameters of the record of the class
    params: Vec<Ty>,
    constructors: Vec<(String, Vec<Ty>)>,
}

/// data T(a, …) = K₀(A, …) | K₁(…) | …  and further declarations after  and
fn data_statement(h: &Hum, ts: &[HTok]) -> R<Vec<Stmt>> {
    let parts: Vec<&[HTok]> = ts.split(|t| matches!(t, HTok::Id(w) if w == "and")).collect();
    let mut heads = vec![];
    for p in &parts {
        match p.first() {
            Some(HTok::Id(n)) if h.doc.find(n, &["class"]).is_none() && !h.classes.borrow().contains(n) => heads.push(n.clone()),
            Some(t) => return parse_err(format!("name occupied: {} is already a class", tok_text(t))),
            None => return parse_err("data <Class> = <constructor> | …"),
        }
    }
    h.classes.borrow_mut().extend(heads.iter().cloned());
    let group: HashSet<String> = heads.iter().cloned().collect();
    let mut datas = vec![];
    for (p, name) in parts.iter().zip(&heads) {
        let (r, m) = class_params(&p[1..])?;
        if !r.first().map_or(false, |t| is_op(t, "=")) {
            return parse_err(format!("missing = in the declaration of the class {}", name));
        }
        let vars: Vec<Ty> = CLASS_VARS.iter().take(m.len()).map(|v| Ty::V(v.to_string())).collect();
        let mut constructors: Vec<(String, Vec<Ty>)> = vec![];
        let mut q = &r[1..];
        loop {
            let k = match q.first() {
                Some(HTok::Id(k)) => k.clone(),
                _ => return parse_err(format!("a constructor of {} is a name", name)),
            };
            if constructors.iter().any(|c| c.0 == k) {
                return parse_err(format!("name occupied: the constructor {} is declared twice", k));
            }
            q = &q[1..];
            let mut fields = vec![];
            if q.first().map_or(false, |t| is_op(t, "(")) {
                let (a, q1) = class_args(h, name, &q[1..])?;
                fields = a;
                q = q1;
            }
            for f in &fields {
                let simple = match f {
                    Ty::K(n, a) if group.contains(n) => !a.iter().any(|x| mentions_class(x, &group)),
                    Ty::K(n, a) if (n == "𝔏" || n == "Set") && a.len() == 1 => match &a[0] {
                        Ty::K(m, b) if group.contains(m) => !b.iter().any(|x| mentions_class(x, &group)),
                        c => !mentions_class(c, &group),
                    },
                    c => !mentions_class(c, &group),
                };
                if !simple {
                    return parse_err(format!(
                        "{}: a field of {} is the class itself, a List or a Set of it, or a class that does not mention it: a deeper use goes through a class of its own",
                        name, k
                    ));
                }
            }
            constructors.push((spec_name(h, &k), fields));
            match q.first() {
                None => break,
                Some(t) if is_op(t, "|") => q = &q[1..],
                Some(t) => return parse_err(format!("unexpected {}", show_tok(t))),
            }
        }
        let params = vars.iter().map(|v| record_class(v.clone())).collect();
        datas.push(Data { name: name.clone(), class: Ty::K(name.clone(), vars), params, constructors });
    }
    // inhabited: some constructor needs only values of inhabited classes (a list or a set can be empty)
    let mut full: HashSet<String> = HashSet::new();
    loop {
        let more: Vec<String> = datas
            .iter()
            .filter(|d| !full.contains(&d.name))
            .filter(|d| d.constructors.iter().any(|(_, fs)| fs.iter().all(|f| !matches!(f, Ty::K(n, _) if group.contains(n) && !full.contains(n)))))
            .map(|d| d.name.clone())
            .collect();
        if more.is_empty() {
            break;
        }
        full.extend(more);
    }
    if let Some(d) = datas.iter().find(|d| !full.contains(&d.name)) {
        return parse_err(format!("the class {} has no value: every constructor needs a value of the class itself", d.name));
    }
    let erased = |c: &Ty| app("fdᴷ", vec![Term::Asc(Box::new(var("𝔎")), c.clone())]);
    let leaves: Vec<Ty> = datas.iter().flat_map(|d| d.constructors.iter().flat_map(|c| c.1.iter())).filter(|f| !mentions_class(f, &group)).cloned().collect();
    let mut out = vec![];
    for d in &datas {
        out.push(Stmt::Decl(d.name.clone(), chain_of(&vec![Ty::K("𝒦".to_string(), vec![]); d.params.len()], Ty::K("𝒦".to_string(), vec![]))));
    }
    for d in &datas {
        let rec = record_name(&d.name);
        out.push(Stmt::Decl(rec.clone(), chain_of(&d.params, record_class(d.class.clone()))));
        out.push(Stmt::Fact(app("⊩", vec![var(&rec)])));
    }
    for d in &datas {
        let rec = record_name(&d.name);
        let text = |c: &Ty| app("nmᴷ", vec![Term::Asc(Box::new(var("𝔎")), c.clone())]);
        let vars: Vec<Ty> = CLASS_VARS.iter().take(d.params.len()).map(|v| Ty::V(v.to_string())).collect();
        let cons = d.constructors.iter().map(|(k, fs)| app("⊗", vec![Term::Str(k.clone()), list_term(fs.iter().map(erased).collect())])).collect();
        let body = app("dataᴷ", vec![app("nmᴰ′", vec![Term::Str(d.name.clone()), list_term(vars.iter().map(text).collect())]), list_term(leaves.iter().map(erased).collect()), list_term(cons)]);
        out.push(Stmt::Def(rec, vec![], body));
        let many = d.constructors.len() > 1;
        for (i, (k, fs)) in d.constructors.iter().enumerate() {
            let xs: Vec<String> = (1..=fs.len()).map(|j| format!("x{}", j)).collect();
            let tag = Term::Num(big_numeral_text(&Int::from_u64(i as u64)));
            let all: Vec<Ty> = d.params.iter().chain(fs).cloned().collect();
            out.push(Stmt::Decl(k.clone(), chain_of(&all, d.class.clone())));
            let codes = list_term(xs.iter().map(|x| app("enᴷ", vec![var(x)])).collect());
            out.push(Stmt::Def(k.clone(), xs, app(if many { "knᴰ" } else { "roᴰ" }, vec![tag.clone(), codes])));
            if many {
                let test = format!("is_{}", k);
                out.push(Stmt::Decl(test.clone(), chain_of(&[d.class.clone()], Ty::K("𝔹".to_string(), vec![]))));
                out.push(Stmt::Def(test, vec!["x".to_string()], app("isᴰ", vec![tag.clone(), var("x")])));
            }
            for (j, f) in fs.iter().enumerate() {
                let field = format!("{}_{}", k, j + 1);
                let from: Vec<Ty> = d.params.iter().cloned().chain([d.class.clone()]).collect();
                out.push(Stmt::Decl(field.clone(), chain_of(&from, f.clone())));
                let place = Term::Num(big_numeral_text(&Int::from_u64(j as u64)));
                let t = if many { app("pjᴰ", vec![Term::Asc(Box::new(var("𝔎")), f.clone()), tag.clone(), place, var("x")]) } else { app("prᴰ", vec![Term::Asc(Box::new(var("𝔎")), f.clone()), place, var("x")]) };
                out.push(Stmt::Def(field, vec!["x".to_string()], t));
            }
        }
    }
    Ok(out)
}

/// class C from D := r
fn class_statement(h: &Hum, ts: &[HTok]) -> R<Vec<Stmt>> {
    let name = match ts.first() {
        Some(HTok::Id(n)) if h.doc.find(n, &["class"]).is_none() && !h.classes.borrow().contains(n) => n.clone(),
        Some(t) => return parse_err(format!("name occupied: {} is already a class", tok_text(t))),
        None => return parse_err("class <Class> from <Class> := <record>"),
    };
    let (r, m) = class_params(&ts[1..])?;
    if !matches!(r.first(), Some(HTok::Id(w)) if w == "from") {
        return parse_err(format!("a class is made from another one:  class {} from <Class> := <record>", name));
    }
    let (base, r1) = class_expr(h, &r[1..])?;
    if !r1.first().map_or(false, |t| is_op(t, ":=")) {
        return parse_err("missing :=");
    }
    h.classes.borrow_mut().insert(name.clone());
    let (body, r2) = hum_expr(h, &r1[1..], 0, &Scope::new())?;
    if let Some(t) = r2.first() {
        return parse_err(format!("unexpected {}", show_tok(t)));
    }
    let vars: Vec<Ty> = CLASS_VARS.iter().take(m.len()).map(|v| Ty::V(v.to_string())).collect();
    let params: Vec<Ty> = vars.iter().map(|v| record_class(v.clone())).collect();
    let class = Ty::K(name.clone(), vars.clone());
    let (rec, own) = (record_name(&name), format!("ℭ‹{}›", name));
    let (to, from) = (format!("to_{}", name), format!("from_{}", name));
    let with = |ps: &[Ty], r: Ty| chain_of(&params.iter().chain(ps).cloned().collect::<Vec<_>>(), r);
    let text = |c: &Ty| app("nmᴷ", vec![Term::Asc(Box::new(var("𝔎")), c.clone())]);
    let label = app("nmᴰ′", vec![Term::Str(name.clone()), list_term(vars.iter().map(text).collect())]);
    // the class says which record is meant, when the declaration has parameters
    let made = if vars.is_empty() { var(&own) } else { Term::Asc(Box::new(var(&own)), record_class(base.clone())) };
    Ok(vec![
        Stmt::Decl(name.clone(), chain_of(&vec![Ty::K("𝒦".to_string(), vec![]); vars.len()], Ty::K("𝒦".to_string(), vec![]))),
        Stmt::Decl(own.clone(), with(&[], record_class(base.clone()))),
        Stmt::Def(own.clone(), vec![], body),
        Stmt::Decl(rec.clone(), with(&[], record_class(class.clone()))),
        Stmt::Fact(app("⊩", vec![var(&rec)])),
        Stmt::Def(rec, vec![], app("rnᴰ", vec![Term::Str(name.clone()), label.clone(), made.clone()])),
        Stmt::Decl(to.clone(), with(&[base.clone()], class.clone())),
        Stmt::Def(to, vec!["x".to_string()], app("toᴰ", vec![label, made, var("x")])),
        Stmt::Decl(from.clone(), with(&[class], base)),
        Stmt::Def(from, vec!["x".to_string()], app("asᴰ", vec![var("x")])),
    ])
}

pub fn hum_statement(h: &Hum, line: &str) -> R<Vec<Stmt>> {
    let ts = lex_hum(line)?;
    if let (Some(HTok::Id(w)), Some(HTok::Id(n))) = (ts.first(), ts.get(1)) {
        if n != "in" && w == "data" {
            return data_statement(h, &ts[1..]);
        }
        if n != "in" && w == "class" {
            return class_statement(h, &ts[1..]);
        }
    }
    if let Some(k) = ts.iter().position(|t| matches!(t, HTok::Id(w) if w == "subseteq")) {
        let (a, ra) = class_expr(h, &ts[..k])?;
        let (b, rb) = class_expr(h, &ts[k + 1..])?;
        if !ra.is_empty() || !rb.is_empty() {
            return parse_err("assertion failed");
        }
        return Ok(vec![Stmt::Fact(app("⊆", vec![type_to_term(&a), type_to_term(&b)]))]);
    }
    match ts.first() {
        Some(HTok::Id(name)) => {
            let r0 = &ts[1..];
            let (params, r1) = if r0.first().map_or(false, |t| is_op(t, "(")) { param_list(&r0[1..])? } else { (vec![], r0) };
            match r1.first() {
                Some(HTok::Id(w)) if w == "in" => {
                    let (cls, r3) = class_expr(h, &r1[1..])?;
                    if r3.is_empty() {
                        if !params.is_empty() {
                            return parse_err(format!("{}: a declaration without := takes no parameters", name));
                        }
                        return Ok(vec![Stmt::Decl(spec_name(h, name), cls)]);
                    }
                    if is_op(&r3[0], ":=") {
                        let sc: Scope = params.iter().cloned().collect();
                        let (body, r5) = hum_expr(h, &r3[1..], 0, &sc)?;
                        let sp = spec_name(h, name);
                        if let Some(t) = r5.first() {
                            return parse_err(format!("unexpected {}", show_tok(t)));
                        }
                        return Ok(vec![Stmt::Decl(sp.clone(), cls), Stmt::Def(sp, params, body)]);
                    }
                    parse_err("missing :=")
                }
                _ => parse_err(format!("declare the class first:  {} in <Class> := …", name)),
            }
        }
        _ => parse_err(format!("statement must start with a name: {}", py_repr(line))),
    }
}

pub fn hum_statements(h: &Hum, text: &str) -> R<Vec<Stmt>> {
    let mut out = vec![];
    for l in hum_logical_lines(text) {
        out.extend(hum_statement(h, &l)?);
    }
    Ok(out)
}
