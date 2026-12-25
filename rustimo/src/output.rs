//! output.rs -- printing values: the output side of the three notations, and the `main` entry point (counterpart
//! of pymo/output.py).
//!
//! A value is printed as a NORMAL-FORM TERM in the chosen notation, so that what is printed can be read back, in that notation, as a
//! term that denotes the same value.  Nothing is computed on the host:
//!   * the normal forms are computed IN THE LANGUAGE:  ⊜ (canonical z/m) for spec and bin numbers, showq / showc (decimal text,
//!     reduced real and imaginary parts) for human numbers, decimals for the approximations shown next to stream elements;
//!   * the host walks the value as its declared class describes it (a list cell by cell, a pair as two parts, a tree node by node),
//!     reads digit strings (a digit is ⊤ or ⊥) and spells them, and turns code points into characters.
//!
//! `main`
//!   * main ∶ 𝕊           its text is the output, written as it is (the program formats itself: lib/text.imo);
//!   * main ∶ 𝔏 𝕊 / 𝔖 𝕊   one line per element (a stream of lines is printed as long as it lasts, or `n` lines);
//!   * any other class    the value, as a normal-form term in the output notation, and a newline.
//!
//! Statements (class Prop, spec Ω): a value of Ω is the CODE of a statement in simplest form (computed in the language by
//! simplify′).  The host spells the code in the human notation (Speller); for spec and bin output that text is read again — in the
//! program's context — by the human reader and the class checker, and the resulting spec term is printed.
use crate::base::*;
use crate::core::*;
use crate::hum::*;
use crate::program::Program;
use crate::syntax::*;
use crate::classes::*;
use std::cell::RefCell;
use std::collections::{HashMap, HashSet};

pub const MODES: [&str; 4] = ["bin", "spec", "hum", "text"];

pub const UNDETERMINED: &str = "undetermined: this truth value is neither proved nor refuted — a statement that depends on its free parameters, or a relation on ℝ[i] that no rule decides (declare it Prop to print its simplest form instead of a Bool)";

pub enum Cell {
    Cons(V, V),
    Nil,
}

pub struct Printer<'a> {
    pub p: &'a Program,
    pub mode: String,
    pub n: usize,
    /// the symbols x‹D› of the statement that is being spelled -> their names in a text that is read again
    local: RefCell<Vec<(String, String)>>,
    /// the symbols of the set-builders around the code that is being spelled
    open: RefCell<Vec<String>>,
    /// the symbol that the name of a set-builder in a text is read as -> its symbol
    renamed: RefCell<HashMap<String, String>>,
}

fn esc(q: char, s: &str) -> String {
    let mut out = String::new();
    for c in s.chars() {
        match c {
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\t' => out.push_str("\\t"),
            c if c == q => {
                out.push('\\');
                out.push(c);
            }
            c => out.push(c),
        }
    }
    out
}

impl<'a> Printer<'a> {
    pub fn new(p: &'a Program, mode: &str, n: usize) -> Printer<'a> {
        Printer { p, mode: mode.to_string(), n, local: RefCell::new(vec![]), open: RefCell::new(vec![]), renamed: RefCell::new(HashMap::new()) }
    }

    fn m(&self) -> &Machine {
        self.p.machine()
    }

    fn c(&self) -> &Checker {
        &self.p.checker
    }

    fn hum(&self) -> bool {
        self.mode == "hum"
    }

    /// take a list / string cell apart; ⍰ (an undetermined Boolean inside the text) is reported, never printed as text
    pub fn cell_of(&self, v: &V) -> R<Cell> {
        match self.m().cell_or_nil(v)? {
            Val::Cons(h, t) => Ok(Cell::Cons(h, t)),
            Val::Nil => Ok(Cell::Nil),
            _ => print_err(UNDETERMINED),
        }
    }

    /// a field of the record of a class (lib/class.imo: enᴷ, prᴷ, …), applied to arguments
    fn field(&self, f: &str, cls: &Ty, args: &[V]) -> R<V> {
        let rec = self.c().record(cls).map_err(Err::Print)?;
        let g = self.m().term(&Term::App(Box::new(var(f)), vec![rec]))?;
        Ok(self.m().app(&g, args))
    }

    /// the code of a value (Definition 7.9, mode bin); of a stream, the code of the element n
    fn code_of(&self, v: &V, raw: &Ty) -> R<String> {
        let cls = self.c().norm(raw);
        if let Ty::K(hd, args) = &cls {
            if hd == "𝔖" {
                return self.code_of(&self.m().stream_nth(v, self.n)?, &args[0]);
            }
        }
        self.digits_str(&self.field("enᴷ", &cls, &[v.clone()])?)
    }

    fn boolean_of(&self, v: &V) -> R<bool> {
        match self.m().apply_whnf(v, &[self.m().vt.clone(), self.m().vf.clone()])? {
            Val::T => Ok(true),
            Val::F => Ok(false),
            _ => print_err(UNDETERMINED),
        }
    }

    fn call(&self, f: &str, args: &[V]) -> R<V> {
        self.m().call_g(f, args)
    }

    /// a 𝕊 value -> String (code point by code point)
    pub fn text_of(&self, v: &V) -> R<String> {
        let mut out = String::new();
        let mut cell = self.cell_of(v)?;
        loop {
            match cell {
                Cell::Nil => return Ok(out),
                Cell::Cons(h, t) => {
                    out.push(self.char_of(&h)?);
                    cell = self.cell_of(&t)?;
                }
            }
        }
    }

    /// a 𝕮 value (a natural numeral, as a ℚ[i] pair) -> character; its canonical form is a pair (n, 1)
    pub fn char_of(&self, v: &V) -> R<char> {
        Ok(self.m().char_code(v)?.and_then(char::from_u32).unwrap_or('\u{fffd}'))
    }

    /// a character of a text that is written as UTF-8: a surrogate has no encoding (Definition 7.9)
    fn char_out(&self, v: &V) -> R<String> {
        match self.m().char_code(v)? {
            Some(0x110000) => Ok(String::new()),
            Some(c) => match char::from_u32(c) {
                Some(ch) => Ok(ch.to_string()),
                None => print_err(format!("the code point U+{:04X} is a surrogate: it has no UTF-8 encoding, so this text cannot be written", c)),
            },
            None => Ok('\u{fffd}'.to_string()),
        }
    }

    /// a character inside a literal; a surrogate is written \\u{D800}
    fn char_lit(&self, q: char, v: &V) -> R<String> {
        Ok(match self.m().char_code(v)? {
            Some(0x110000) => String::new(),
            Some(c) if (0xD800..=0xDFFF).contains(&c) => format!("\\u{{{:X}}}", c),
            Some(c) => esc(q, &char::from_u32(c).unwrap_or('\u{fffd}').to_string()),
            None => '\u{fffd}'.to_string(),
        })
    }

    fn string_lit(&self, v: &V) -> R<String> {
        let mut out = String::new();
        let mut cell = self.cell_of(v)?;
        while let Cell::Cons(h, t) = cell {
            out.push_str(&self.char_lit('"', &h)?);
            cell = self.cell_of(&t)?;
        }
        Ok(format!("\"{}\"", out))
    }

    fn digits_str(&self, v: &V) -> R<String> {
        Ok(numeral(&self.m().to_list(v)?))
    }

    fn is_class(&self, cls: &Ty, name: &str) -> bool {
        self.c().leq(cls, &kk(name)) && self.c().leq(&kk(name), cls)
    }

    /// the normal-form term of v (of class cls) in spec or hum notation (bin is spelled from spec)
    pub fn term_of(&self, v: &V, raw: &Ty) -> R<String> {
        let c = self.c();
        let hum = self.hum();
        let cls = c.norm(raw);
        let (hd, args) = match &cls {
            Ty::K(hd, args) => (hd.as_str(), args),
            _ => return print_err(format!("cannot print a value whose class is not known ({})", show_type(raw))),
        };
        if hd == "Rel" {
            return self.term_of(v, &args[0]); // the same value, relative to the assumptions of a formal system
        }
        if cls == prop_ty() {
            return self.statement(v, Some(&cls));
        }
        if hd == "Cls" || hd == CODED {
            return self.statement(v, Some(&Ty::K("Cls".to_string(), args.clone()))); // a set is the code of its set term
        }
        if cls == kk("Param") {
            // a formal name prints as the identifier it spells (bin has only the term)
            let s = self.text_of(v)?;
            return Ok(if self.mode == "bin" { format!("(sym \"{}\")", esc('"', &s)) } else { s });
        }
        if self.is_class(raw, "𝕊") || (hd == "𝔏" && !args.is_empty() && c.norm(&args[0]) == kk("𝕮")) {
            return self.string_lit(v);
        }
        if c.leq(raw, &kk("𝕮")) {
            return Ok(format!("'{}'", self.char_lit('\'', v)?));
        }
        if c.leq(raw, &num_ty()) && cls != kk("Code") {
            // (a raw code prints as itself, docs/spec Definition 6.5: its record below)
            return self.number(v, raw);
        }
        if hd == "𝔹" {
            let b = self.boolean_of(v)?;
            return Ok(if hum {
                if b { "true" } else { "false" }
            } else if b {
                "⊤"
            } else {
                "⊥"
            }
            .to_string());
        }
        if hd == "𝔒" {
            let k = self.m().to_ord(v)? as usize;
            let names = if hum { ["less", "same", "greater"] } else { ["⋖", "≖", "⋗"] };
            return Ok(names[k.min(2)].to_string());
        }
        if hd == "𝔏" {
            let el = &args[0];
            self.cell_of(v)?;
            if c.norm(el) == bool_ty() && !hum {
                return Ok(format!("(◀ {})", self.digits_str(v)?));
            }
            let mut items = vec![];
            let mut cell = self.cell_of(v)?;
            loop {
                match cell {
                    Cell::Nil => break,
                    Cell::Cons(h, t) => {
                        items.push(self.term_of(&h, el)?);
                        cell = self.cell_of(&t)?;
                    }
                }
            }
            if hum {
                return Ok(format!("[{}]", items.join(", ")));
            }
            let mut out = "⊘".to_string();
            for x in items.into_iter().rev() {
                out = format!("(∷ {} {})", x, out);
            }
            return Ok(out);
        }
        if hd == "𝔓" {
            let (a, b) = self.m().to_pair(v)?;
            let x = self.term_of(&a, &args[0])?;
            let y = self.term_of(&b, &args[1])?;
            return Ok(if hum { format!("pair({}, {})", x, y) } else { format!("(⊗ {} {})", x, y) });
        }
        if hd == "𝔗" {
            let (tag, body) = self.m().to_pair(v)?;
            if self.m().to_bool(&tag)? {
                let (a, b) = self.m().to_pair(&body)?;
                let x = self.term_of(&a, &cls)?;
                let y = self.term_of(&b, &cls)?;
                return Ok(if hum { format!("node({}, {})", x, y) } else { format!("(❁ {} {})", x, y) });
            }
            let x = self.term_of(&body, &args[0])?;
            return Ok(if hum { format!("leaf({})", x) } else { format!("(❀ {})", x) });
        }
        if hd == "𝔖" {
            let e = self.m().stream_nth(v, self.n)?;
            return self.term_of(&e, &args[0]);
        }
        if hd == "→" || hd == "𝔄" {
            return print_err(format!("a value of class {} has no normal form to print (it is a function)", show_type(raw)));
        }
        // every other class prints as its record says
        let set = !self.hum() && has_set(&cls); // a set keeps the human text of its condition
        let flag = self.m().global(if self.hum() || set { "⊤" } else { "⊥" })?;
        let text = self.spelled(&self.text_of(&self.field("prᴷ", &cls, &[flag, v.clone()])?)?)?;
        if set {
            self.local.borrow_mut().clear();
            self.renamed.borrow_mut().clear();
            return self.reread(&text, Some(&cls));
        }
        Ok(text)
    }

    /// the text of a value, or of a failure, with the statements in it: lib/struct.imo writes the code of each between two marks
    fn spelled(&self, text: &str) -> R<String> {
        let (mut out, mut rest) = (String::new(), text);
        while let Some((before, after)) = rest.split_once('\u{e0f0}') {
            let (digits, after) = after.split_once('\u{e0f1}').unwrap_or((after, ""));
            let code = self.m().term(&app("◀", vec![Term::Num(digits.to_string())]))?;
            out.push_str(before);
            out.push_str(&self.statement(&self.field("deᴷ", &prop_ty(), &[code])?, None)?);
            rest = after;
        }
        Ok(out + rest)
    }

    fn number(&self, v: &V, cls: &Ty) -> R<String> {
        if self.hum() {
            let f = if self.c().leq(cls, &kk("ℚ")) { "showq" } else { "showc" };
            let t = self.call(f, &[v.clone()])?;
            return self.text_of(&t);
        }
        let canon = self.call("⊜", &[v.clone()])?;
        let (z, m) = self.m().to_pair(&canon)?;
        let zt = self.digits_str(&z)?;
        let mt = self.digits_str(&m)?;
        Ok(if mt == "1" { zt } else { format!("(÷ {} {})", zt, mt) })
    }

    // ------------------------------------------------------------ statements (class Ω)
    fn statement(&self, v: &V, cls: Option<&Ty>) -> R<String> {
        self.local.borrow_mut().clear();
        self.open.borrow_mut().clear();
        self.renamed.borrow_mut().clear();
        let text = self.spell(v)?;
        if cls == Some(&prop_ty()) && text == "undetermined" {
            return print_err(NO_STATEMENT); // the verdict `undetermined` is a value and not a statement
        }
        if self.hum() {
            Ok(text)
        } else {
            self.reread(&text, cls)
        }
    }

    /// the spec term of a human statement, read in the program's context (free parameters declared): the checker chooses ≐ or ≐ᴿ, inserts
    /// ⇡ and prop, and marks statements — the marks are dropped, the term is what a reader of the output reads back
    fn reread(&self, text: &str, want: Option<&Ty>) -> R<String> {
        let parsed: R<Term> = (|| {
            let ts = lex_hum(text)?;
            let own: HashSet<String> = self.local.borrow().iter().map(|(_, a)| a.clone()).collect();
            let (term, rest) = hum_expr(&self.p.hum, &ts, 0, &own)?;
            if let Some(t) = rest.first() {
                return parse_err(format!("unexpected {}", show_tok(t)));
            }
            Ok(term)
        })();
        let term = match parsed {
            Ok(t) => t,
            Err(Err::Parse(e)) => return print_err(format!("the statement {} cannot be read in the human notation ({})", py_repr(text), e)),
            Err(e) => return Err(e),
        };
        // the names of the symbols x‹D› in the text stand for these symbols
        let env: HashMap<String, Option<String>> = self.local.borrow().iter().map(|(n, a)| (a.clone(), Some(n.clone()))).collect();
        let mut own = None; // a checker of its own, for a text that declares symbols: a set-builder, a quantifier
        let declares = !env.is_empty() || ["{", "exists", "forall"].iter().any(|w| text.contains(w));
        let read = if !declares { Ok(term) } else { own.insert(self.c().clone()).elaborate(&term, &env) };
        let c = own.as_ref().unwrap_or_else(|| self.c());
        match read.and_then(|t| match want {
            Some(w) if has_set(w) => c.synth_in(&vec![], &t, w),
            _ => c.synth(&vec![], &t),
        }) {
            Err(e) => print_err(format!("the statement {} does not read back in this program: {}", py_repr(text), e)),
            Ok((cls, t)) => match want.map_or(Some(t.clone()), |w| c.fit(&t, &cls, w)) {
                None => print_err(format!(
                    "{} reads back as a {}, not as a {}",
                    py_repr(text),
                    show_type(&cls),
                    want.filter(|w| **w != prop_ty()).map_or("statement".to_string(), show_type)
                )),
                Some(fitted) => Ok(pp_term(&rename(&strip_quotes(&fitted), &self.renamed.borrow()))),
            },
        }
    }

    /// the remark printed after a stream element (none in bin: the binary notation has no comments)
    fn comment(&self, v: &V, cls0: &Ty) -> R<String> {
        let c = self.c();
        let cls = c.norm(cls0);
        if let Ty::K(hd, args) = &cls {
            if hd == "𝔖" && args.len() == 1 && self.mode != "bin" {
                let el = &args[0];
                let mark = if self.hum() { "--" } else { "⍝" };
                let mut approx = String::new();
                if c.leq(el, &num_ty()) {
                    let x = self.m().stream_nth(v, self.n)?;
                    let re_v = self.call("ℜ", &[x.clone()])?;
                    let re = self.text_of(&self.call("decimals", &[re_v, self.lit(12)?])?)?;
                    let im = self.call("ℑ", &[x])?;
                    let eq0 = self.call("≐", &[im.clone(), self.lit(0)?])?;
                    if !self.m().to_bool(&eq0)? {
                        let imt = self.text_of(&self.call("decimals", &[im, self.lit(12)?])?)?;
                        approx = format!(
                            ", ≈ {} {} {} i",
                            re,
                            if imt.starts_with('-') { "-" } else { "+" },
                            imt.trim_start_matches('-')
                        );
                    } else {
                        approx = format!(", ≈ {}", re);
                    }
                }
                return Ok(format!("   {} element {} of the stream{}", mark, self.n, approx));
            }
        }
        Ok(String::new())
    }

    /// the language value of a small natural number, built from its digits (the reader's numeral expansion)
    fn lit(&self, k: u64) -> R<V> {
        let m = self.m();
        let digits = m.list_value(&to_digits(&(crate::bigint::Int::from_u64(k), crate::bigint::Int::zero())))?;
        let one = m.list_value(&[1])?;
        m.call_g("⊗", &[digits, one])
    }

    pub fn show_value(&self, v: &V, cls: &Ty) -> R<String> {
        if self.mode == "bin" {
            return self.code_of(v, cls);
        }
        Ok(format!("{}{}", self.term_of(v, cls)?, self.comment(v, cls)?))
    }

    // ------------------------------------------------------------ the Speller: the human spelling of the code of a statement
    fn node_of(&self, v: &V) -> R<Node> {
        let not_a_code = || print_err::<Node>(NO_STATEMENT);
        match self.m().apply_whnf(v, &self.m().code_cbs.clone()) {
            Ok(Val::CN(x)) => Ok(Node::N(x)),
            Ok(Val::CS(x)) => Ok(Node::S(x)),
            Ok(Val::CA(f, a)) => Ok(Node::A(f, a)),
            Ok(Val::CL(b)) => Ok(Node::L(b)),
            Ok(Val::CV(k)) => Ok(Node::Var(k)),
            Ok(_) => not_a_code(),
            Err(Err::Eval(_)) => not_a_code(),
            Err(e) => Err(e),
        }
    }

    fn spell(&self, v: &V) -> R<String> {
        Ok(self.go(v, true)?.0)
    }

    fn symbol_name(&self, c: &V) -> R<String> {
        let ds = trim_digits(&self.m().to_list(c)?);
        let b = format!(".{}.", numeral(&ds));
        match self.p.doc1.b2s.get(&b) {
            Some(n) => Ok(n.clone()),
            None => print_err(format!("a statement mentions the symbol code {}, which neither doc 1 nor this program names", b)),
        }
    }

    fn go(&self, v: &V, formula: bool) -> R<Piece> {
        let n = self.node_of(v)?;
        match n {
            Node::N(x) => {
                if formula {
                    match self.m().apply_whnf(&x, &[self.m().vt.clone(), self.m().vf.clone()])? {
                        Val::T => Ok(("true".to_string(), 10, "atom")),
                        Val::F => Ok(("false".to_string(), 10, "atom")),
                        _ => print_err(UNDETERMINED),
                    }
                } else {
                    self.number_piece(&x)
                }
            }
            Node::S(c) => {
                let nm = self.symbol_name(&c)?;
                self.app_piece(&nm, &[], formula)
            }
            Node::A(f, a) => {
                // the spine: head and arguments
                let mut args = vec![a];
                let mut cur = self.node_of(&f)?;
                loop {
                    match cur {
                        Node::A(f2, a2) => {
                            args.push(a2);
                            cur = self.node_of(&f2)?;
                        }
                        other => {
                            args.reverse();
                            return match other {
                                Node::S(c) => {
                                    let nm = self.symbol_name(&c)?;
                                    self.app_piece(&nm, &args, formula)
                                }
                                _ => print_err("a statement applies something that is not a symbol (a λ): it has no human spelling"),
                            };
                        }
                    }
                }
            }
            Node::Var(k) => {
                // the name a set-builder binds: chosen by builder
                let n = self.open.borrow().len();
                match val_digits_small(&self.m().to_list(&k)?) {
                    Some((k, _)) if k >= 1 && k as usize <= n => Ok((hole(n - k as usize), 10, "atom")),
                    _ => print_err("a statement contains a λ or a bound variable: it has no human spelling yet"),
                }
            }
            Node::L(_) => print_err("a statement contains a λ or a bound variable: it has no human spelling yet"),
        }
    }

    /// { x in D | φ }: the bound name is x, or x_2, x_3, … (a name that nothing else in φ has) when φ mentions another x
    fn builder(&self, args: &[V]) -> R<String> {
        let (s, body) = match (self.node_of(&args[0])?, self.node_of(&args[1])?) {
            (Node::S(c), Node::L(b)) => (self.symbol_name(&c)?, b),
            _ => return print_err("a set-builder without a symbol"),
        };
        let d = self.c().sigs.get(&s).and_then(|v| v.first().cloned()).unwrap_or(Ty::F);
        let base = base_name(&s).to_string();
        let own = hole(self.open.borrow().len());
        self.open.borrow_mut().push(s.clone());
        let phi = self.go(&body, true)?.0;
        self.open.borrow_mut().pop();
        if !self.hum() && self.open.borrow().iter().enumerate().any(|(i, o)| *o == s && phi.contains(&hole(i))) {
            return print_err(format!("a set-builder about {} mentions the {} of the one around it: it has no spec term", base, base));
        }
        let (mut x, mut k) = (base.clone(), 1);
        while has_word(&phi, &x) {
            k += 1;
            while k.to_string().contains(['0', '1']) || self.c().sigs.contains_key(&format!("{}_{}", base, k)) {
                k += 1;
            }
            x = format!("{}_{}", base, k);
        }
        self.renamed.borrow_mut().insert(binder_name(&x, &d), s);
        Ok(format!("{{{} in {} | {}}}", x, self.hum_class(&d), phi.replace(&own, &x)))
    }

    /// a function x |-> e of the class c: the text of its domain, the name of its variable, and the text of its value; None when v is no λ or its class
    /// is not known
    fn function(&self, v: &V, c: Option<&Ty>) -> R<Option<(String, String, String)>> {
        let (a, r) = match c.map(|c| self.c().norm(c)) {
            Some(Ty::K(n, a)) if n == "→" && a.len() == 2 && !has_var(&a[0]) => (a[0].clone(), self.c().norm(&a[1])),
            _ => return Ok(None),
        };
        let body = match self.written(v)? {
            Node::L(b) => b,
            _ => return Ok(None),
        };
        let own = hole(self.open.borrow().len());
        self.open.borrow_mut().push(String::new());
        let text = match self.function(&body, Some(&r))? {
            Some((d, x, e)) => format!("{} in {} |-> {}", x, d, e),
            None => self.go(&body, matches!(&r, Ty::K(n, _) if n == "𝔹" || n == "Verdict" || n == "Ω"))?.0,
        };
        self.open.borrow_mut().pop();
        let free = |x: &String| !has_word(&text, x) && !self.c().sigs.contains_key(x);
        let numbered = || (2..).filter(|k: &usize| !k.to_string().contains(['0', '1'])).map(|k| format!("x_{}", k)).find(free);
        let x = ["x", "y", "z", "u", "v", "w"].iter().map(|x| x.to_string()).find(free).or_else(numbered).unwrap_or_default();
        let text = text.replace(&own, &x);
        Ok(Some((self.hum_class(&a), x, text)))
    }

    /// the set of a quantifier with a budget; None for a whole class
    fn set_text(&self, v: &V) -> R<Option<String>> {
        match self.written(v)? {
            Node::S(c) if self.symbol_name(&c)? == "everyᴷ" => Ok(None),
            _ => Ok(Some(self.go(v, false)?.0)),
        }
    }

    /// the node of a code; of a known value with its term, (known S t), the node of the term t
    fn written(&self, v: &V) -> R<Node> {
        let n = self.node_of(v)?;
        if let Node::A(f, t) = &n {
            if let Node::A(g, _) = self.node_of(f)? {
                if matches!(self.node_of(&g)?, Node::S(c) if self.symbol_name(&c)? == "known") {
                    return self.node_of(t);
                }
            }
        }
        Ok(n)
    }

    /// the human spelling of a class (reverse doc 2; the last name when there are several: \\CC, not \\R)
    fn hum_class(&self, c: &Ty) -> String {
        match c {
            Ty::K(n, a) if a.is_empty() && is_static(n) => {
                let ds: Vec<u8> = n.chars().rev().map(|c| (c == '1') as u8).collect();
                val_digits(&ds).0.to_dec()
            }
            Ty::K(n, a) => {
                let e = self.p.doc2.entries.iter().rev().find(|e| e.role == "class" && e.rhs.len() == 1 && e.rhs[0] == *n);
                let name = e.map_or_else(|| n.clone(), |e| e.hum.clone());
                if a.is_empty() {
                    name
                } else {
                    format!("{}({})", name, a.iter().map(|x| self.hum_class(x)).collect::<Vec<_>>().join(", "))
                }
            }
            _ => show_type(c),
        }
    }

    fn number_piece(&self, q: &V) -> R<Piece> {
        let t = match self.call("showc", &[q.clone()]).and_then(|s| self.text_of(&s)) {
            Ok(t) => t,
            Err(Err::Eval(_)) => return print_err("a statement holds a value that is not a number where a number is expected"),
            Err(e) => return Err(e),
        };
        let p = if t.contains(" + ") || t.contains(" - ") {
            6
        } else if t.ends_with('i') || t.contains('/') {
            7
        } else if t.starts_with('-') {
            8
        } else {
            10
        };
        Ok((t, p, "num"))
    }

    fn app_piece(&self, name: &str, args: &[V], formula: bool) -> R<Piece> {
        if name == "datum" && args.len() == 2 {
            // a literal: the record of its class prints the value
            let leaf = |v: &V| match self.node_of(v)? {
                Node::N(x) => Ok(x),
                _ => print_err("a literal of a statement without its class"),
            };
            let text = self.call("pr_gd", &[leaf(&args[0])?, self.m().term(&var("⊤"))?, leaf(&args[1])?])?;
            return Ok((self.text_of(&text)?, 10, "atom"));
        }
        if (name == "known" || name == "named") && args.len() == 2 {
            return self.go(&args[1], formula);
        }
        // the name of a function at one class, h‹C›, is h; the records in front of its arguments are not written
        let declared: Vec<Option<Ty>>;
        let classes: &[Option<Ty>] = if self.c().is_free(name) {
            declared = self.c().sigs[name].first().map_or(vec![], |t| chain(t).0.into_iter().map(Some).collect());
            &declared
        } else {
            self.c().taken.get(name).map_or(&[], |v| v)
        };
        let name = if self.c().is_free(name) { name } else { base_name(name) };
        let r = self.c().records_of(name, args.len());
        let (args, classes) = (&args[r..], classes.get(r..).unwrap_or(&[]));
        let class = |i: usize| classes.get(i).and_then(|c| c.as_ref());
        let k = args.len();
        if (name == "⊤" || name == "⊥") && k == 0 {
            return Ok((if name == "⊤" { "true" } else { "false" }.to_string(), 10, "atom"));
        }
        if SPELL_TRANSPARENT.contains(&name) && k == 1 {
            return self.go(&args[0], formula && name != "⇡");
        }
        if name == "⊘" && k == 0 {
            return Ok(("[]".to_string(), 10, "atom"));
        }
        if name == "∷" && k == 2 {
            let (first, _, _) = self.go(&args[0], false)?;
            let items = self.list_loop(&args[1], vec![first])?;
            return Ok((format!("[{}]", items.join(", ")), 10, "atom"));
        }
        if (name == "∨" || name == "∨Ω") && k == 2 {
            let a = self.go(&args[0], true)?;
            let b = self.go(&args[1], true)?;
            return Ok((format!("{} or {}", par(&a, 3, &["and"]), par(&b, 2, &["and"])), 2, "or"));
        }
        if (name == "∧" || name == "∧Ω") && k == 2 {
            let a = self.go(&args[0], true)?;
            let b = self.go(&args[1], true)?;
            return Ok((format!("{} and {}", par(&a, 4, &[]), par(&b, 3, &[])), 3, "and"));
        }
        if (name == "¬" || name == "¬Ω") && k == 1 {
            let a = self.go(&args[0], true)?;
            return Ok((format!("not {}", par(&a, 4, &[])), 4, "not"));
        }
        if QUANTIFY.contains(&name) && k == 2 {
            let set = self.builder(args)?; // { x in D | φ }
            let inner = set.strip_prefix("{ ").or(set.strip_prefix('{')).unwrap_or(&set);
            let inner = inner.strip_suffix(" }").or(inner.strip_suffix('}')).unwrap_or(inner);
            let q = if name == "∀Ω" { "forall" } else { "exists" };
            return Ok((format!("{} {}", q, inner.replacen(" | ", " . ", 1)), 0, "quantifier"));
        }
        if name == "setb" && k == 2 {
            return Ok((self.builder(args)?, 10, "atom"));
        }
        if ENUM.contains(&name) && k == 1 {
            let (t, _, _) = self.go(&args[0], false)?;
            if t.starts_with('[') {
                return Ok((format!("{{{}}}", &t[1..t.len() - 1]), 10, "atom"));
            }
        }
        let sub = FORMULA_ARGS.contains(&name);
        let entry = self.rev_entry(name);
        let h: String = entry.map_or_else(|| self.own(name), |e| e.hum.clone());
        let role: &str = entry.map_or("value", |e| e.role.as_str());
        let prec = entry.and_then(|e| e.prec).unwrap_or(0);
        if matches!(role, "infixl" | "infixr" | "infix") && k == 2 {
            let a = self.go(&args[0], sub)?;
            let b = self.go(&args[1], sub)?;
            let (ln, rn) = if h == "^" {
                (10, prec)
            } else if role == "infixl" {
                (prec, if ASSOC.contains(&h.as_str()) { prec } else { prec + 1 })
            } else if role == "infixr" {
                (prec + 1, prec)
            } else {
                (prec + 1, prec + 1)
            };
            let sep = if TIGHT.contains(&h.as_str()) { h.clone() } else { format!(" {} ", h) };
            return Ok((format!("{}{}{}", par(&a, ln, &[]), sep, par(&b, rn, &[])), prec, "op"));
        }
        if role == "prefix" && k == 1 {
            let a = self.go(&args[0], sub)?;
            let x0 = par(&a, prec, &[]);
            let x = if h == "-" && x0.starts_with('-') { format!("({})", a.0) } else { x0 };
            let first_alpha = h.chars().next().map_or(false, |c| c.is_alphabetic());
            return Ok((if first_alpha { format!("{} {}", h, x) } else { format!("{}{}", h, x) }, prec, "op"));
        }
        if k == 0 && role == "value" {
            return Ok((h, 10, "atom"));
        }
        if (h == "forall" || h == "exists") && (k == 2 || k == 3) {
            // a quantifier, without or with a budget
            if let Some((d, x, e)) = self.function(&args[0], class(0))? {
                let d = self.set_text(&args[1])?.unwrap_or(d);
                let within = if k == 3 { format!(" within {}", self.go(&args[2], false)?.0) } else { String::new() };
                return Ok((format!("{} {} in {}{} . {}", h, x, d, within, e), 0, "quantifier"));
            }
        }
        if role != "value" {
            return print_err(format!("{} applied to {} argument(s) has no human spelling", h, k));
        }
        let mut as_ = vec![];
        for (i, a) in args.iter().enumerate() {
            // a λ is written with the class of its variable
            as_.push(match self.function(a, class(i))? {
                Some((d, x, e)) => format!("{} in {} |-> {}", x, d, e),
                None => self.go(a, sub)?.0,
            });
        }
        Ok((format!("{}({})", h, as_.join(", ")), 10, "atom"))
    }

    /// the text of a symbol of the program: its name, or for x‹D› the name x — when the text is read again, a name nothing else has
    fn own(&self, name: &str) -> String {
        let x = base_name(name);
        if self.hum() {
            return self.c().hum_name(name).to_string();
        }
        if x == name {
            return x.to_string();
        }
        let mut local = self.local.borrow_mut();
        if let Some((_, a)) = local.iter().find(|(n, _)| n == name) {
            return a.clone();
        }
        let k = (local.len()..).find(|k| {
            let a = format!("{}_{}", x, k);
            !self.c().sigs.contains_key(&a) && !local.iter().any(|(_, b)| *b == a)
        });
        let a = format!("{}_{}", x, k.unwrap_or(0));
        local.push((name.to_string(), a.clone()));
        a
    }

    fn list_loop(&self, rest: &V, mut acc: Vec<String>) -> R<Vec<String>> {
        let bad = || print_err::<Vec<String>>("a list code that does not end in ⊘");
        let mut cur = rest.clone();
        loop {
            match self.node_of(&cur)? {
                Node::S(c) => {
                    return if self.symbol_name(&c)? == "⊘" { Ok(acc) } else { bad() };
                }
                Node::A(f, a) => match self.node_of(&f)? {
                    Node::A(f2, a2) => match self.node_of(&f2)? {
                        Node::S(c) => {
                            if self.symbol_name(&c)? == "∷" {
                                let (x, _, _) = self.go(&a2, false)?;
                                acc.push(x);
                                cur = a;
                            } else {
                                return bad();
                            }
                        }
                        _ => return bad(),
                    },
                    _ => return bad(),
                },
                _ => return bad(),
            }
        }
    }

    /// reverse doc 2: the first entry that has the spec symbol on its right
    fn rev_entry(&self, spec: &str) -> Option<&Entry> {
        self.p.doc2.entries.iter().find(|e| matches!(e.role.as_str(), "value" | "infixl" | "infixr" | "infix" | "prefix") && e.rhs.iter().any(|x| x == spec))
    }
}

enum Node {
    N(V),
    S(V),
    A(V, V),
    L(V),
    Var(V),
}

/// stands for the bound name of the i-th open set-builder in a text that is not finished
fn hole(i: usize) -> String {
    char::from_u32(0xE000 + i as u32).unwrap_or('?').to_string()
}

fn has_word(text: &str, x: &str) -> bool {
    text.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_' || (c >= '\u{80}' && !('\u{e000}'..'\u{e100}').contains(&c)))).any(|w| w == x)
}

/// the term t with the symbols m[n] for the symbols n
/// text, precedence, kind
type Piece = (String, i64, &'static str);

const FORMULA_ARGS: [&str; 13] = ["∧", "∨", "¬", "⇒", "⇔", "∧Ω", "∨Ω", "¬Ω", "⇒Ω", "⇔Ω", "prop", "decide", "code_rd"];
const SPELL_TRANSPARENT: [&str; 4] = ["⇡", "prop", "decide", "code_rd"];
const TIGHT: [&str; 3] = ["*", "/", "^"];
const ASSOC: [&str; 2] = ["+", "*"];

fn par(p: &Piece, need: i64, avoid: &[&str]) -> String {
    if p.1 < need || avoid.contains(&p.2) {
        format!("({})", p.0)
    } else {
        p.0.clone()
    }
}

fn strip_quotes(t: &Term) -> Term {
    match t {
        Term::Quote(e, _) => strip_quotes(e),
        Term::App(f, args) => Term::App(Box::new(strip_quotes(f)), args.iter().map(strip_quotes).collect()),
        Term::Lam(ps, b) => Term::Lam(ps.clone(), Box::new(strip_quotes(b))),
        _ => t.clone(),
    }
}

// ---------------------------------------------------------------- main
pub fn output_mode(p: &Program, override_: Option<&str>, name: &str) -> String {
    if let Some(m) = override_ {
        return m.to_string();
    }
    if let Some(m) = &p.out_mode {
        return m.clone();
    }
    if let Some(cls) = p.checker.sigs.get(name).and_then(|v| v.first()) {
        if p.checker.is_text(cls) {
            return "text".to_string();
        }
    }
    p.notation_of.get(name).cloned().unwrap_or_else(|| "spec".to_string())
}

/// evaluate `main` and write its output; returns the output notation used.  A free parameter whose value is
/// demanded is reported (Err::Print), as an undetermined truth value is; a placeholder ends the run (Err::Placeholder).
pub fn run_main(p: &Program, mode0: Option<&str>, n: Option<usize>, write: &mut dyn FnMut(&str)) -> R<String> {
    match run_main_inner(p, mode0, n, write) {
        Err(Err::Demand(m)) => Err(Err::Print(m)),
        Err(Err::Refused(m)) if m.contains('\u{e0f0}') => Err(Err::Refused(Printer::new(p, "hum", n.unwrap_or(10)).spelled(&m)?)),
        other => other,
    }
}

fn run_main_inner(p: &Program, mode0: Option<&str>, n: Option<usize>, write: &mut dyn FnMut(&str)) -> R<String> {
    let c = &p.checker;
    let cls = match c.sigs.get("main").and_then(|v| v.first()) {
        None => return print_err("this program has no main:  define  main ∶ <class>  (spec),  main in <Class> := …  (hum)"),
        Some(cls) => cls.clone(),
    };
    let mode = output_mode(p, mode0, "main");
    p.machine().set_index(n.unwrap_or(10))?;
    let v = p.val("main")?;
    let pr = Printer::new(p, &mode, n.unwrap_or(10));
    if mode == "text" {
        // the text itself, as UTF-8 (the text classes: String and Char)
        if c.leq(&cls, &kk("𝕮")) {
            write(&pr.char_out(&v)?);
            return Ok(mode);
        }
        if !c.leq(&cls, &kk("𝕊")) {
            return print_err(format!("--out text prints a text; main is of class {}, which is not a class of texts", show_type(&cls)));
        }
        let mut cell = pr.cell_of(&v)?;
        while let Cell::Cons(h, t) = cell {
            write(&pr.char_out(&h)?);
            cell = pr.cell_of(&t)?;
        }
        return Ok(mode);
    }
    let s = pr.show_value(&v, &cls)?;
    write(&format!("{}\n", s));
    Ok(mode)
}

#[allow(dead_code)]
fn _unused(_: HashMap<String, String>) {}

/// does the class c contain a class of definition sets?
fn has_set(c: &Ty) -> bool {
    matches!(c, Ty::K(n, a) if n == "Dset" || n == "Sets" || a.iter().any(has_set))
}

const NO_STATEMENT: &str = "undetermined: this verdict is neither proved nor refuted, and it has no simplest form that could be printed as a statement (declare it Verdict to print it)";
