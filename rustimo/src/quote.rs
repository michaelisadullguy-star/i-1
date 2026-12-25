//! quote.rs -- the compiler side of statements (counterpart of pymo/quote.py).  A statement — a relation on ℝ[i],
//! a relation or predicate about a free parameter, a connective with a statement operand (classes.rs marks them Quote φ …) — is simplified
//! from DEFINITIONS whenever it is evaluated or output, so its checked term φ is replaced by a term that builds φ's CODE at run time:
//!
//!     numeral / Char / String / closed number or Boolean     (𝔮ⁿ value)       — decided directly (a subset of ℚ[i] or 𝔹)
//!     symbol                                                (𝔮ˢ code)        — its doc 1 code (a numeral; a local code for the program's own symbols)
//!     free parameter x (x ≔ (sym "x"), or x‹D›)             (𝔮ˢ code of x)   — program-local codes, numbered in DECLARATION order
//!     application, λ, bound variable                        (𝔮ᵃ f a) (𝔮ˡ b) (𝔮ᵛ k)   — de Bruijn indices
//!     a variable bound outside φ, not a number              (𝔮ᵛ k) with k beyond φ's binders: any value, the same for every use
//!     a variable bound outside φ, of class Ω or Cls D       its value (a statement or a set IS its code)
//!     prop b, decide φ, ∧Ω ∨Ω ¬Ω ⇒Ω ⇔Ω                       transparent: the code of b or φ, and the plain connectives ∧ ∨ ¬ ⇒ ⇔
//!     a closed value of a class of codes (a string, …)      (dt_gd R value)  — a literal: the code of the value and the record R of its class
//!     any other closed value (a function, a record)         (kn_gd value c)  — with the code c of its term, for the output
//!     a function that lib/prove.imo does not know           (𝔮ˢ code) with an evaluator in the table (lib/ground.imo): its value at closed arguments
//!
//! and the statement becomes  (simplify′ ε⌜⌝ ⌜φ⌝)  where  ε⌜⌝  is one table, for the whole program, of (code, ⌜definition⌝).
//! Nothing is decided here: this is a spelling of terms as numbers, like the reader's expansion of numerals.
use crate::base::*;
use crate::layers::Doc1;
use crate::syntax::*;
use crate::classes::*;
use std::collections::{HashMap, HashSet};

const UNFOLD: [&str; 7] = ["exp", "sin", "cos", "sinh", "cosh", "log", "atan"];

/// the name of the table of definitions
pub const ENV_NAME: &str = "ε⌜⌝";

/// the views of a statement that need the domains of its parameters: they get the table of definitions
const VIEWS: [(&str, &str); 7] = [
    ("verdict_pair", "pair_dc"),
    ("verdict_pair_at", "pairn_dc"),
    ("rewrite", "rule_sy"),
    ("rewrite_if", "rulc_sy"),
    ("rewrite_equation", "rule_eq_sy"),
    ("axiom", "axiom_sy"),
    ("grounded_system", "gsys_sy"),
];

/// the same under the system that the program installs (lib/system.imo): they get the system in front of the table
const UNDER: [(&str, &str); 4] = [("simplify′", "simplify_under"), ("set′", "set_under"), ("pair_dc", "pair_sy"), ("pairn_dc", "pairn_sy")];

/// the equalities and the disequalities of the classes of codes, with the number of records in front of their two operands
const EQUAL: [(&str, usize, bool); 9] =
    [("≐ˢ", 0, true), ("=param", 0, true), ("eqz2", 0, true), ("≐ⱽ", 1, true), ("⩶", 1, true), ("≠ⱽ", 1, false), ("≠ʳ", 1, false), ("≐ᴮ", 0, true), ("≠ᴮ", 0, false)];

/// the set terms of lib/finset.imo and the operations of lib/sets.imo that they are written with
const SET_OPS: [(&str, usize, &str); 12] =
    [("∪ᴰ", 0, "∪ᶜ"), ("∩ᴰ", 0, "∩ᶜ"), ("∖ᴰ", 0, "∖ᶜ"), ("∁ᴰ", 0, "∁ᶜ"), ("∪ˢ", 0, "∪ᶜ"), ("∩ˢ", 1, "∩ᶜ"), ("∖ˢ", 1, "∖ᶜ"), ("set_enum", 1, ""), ("cls_enum", 1, ""), ("cls_finite", 1, ""), ("cls_dset", 1, ""), ("dset_finite", 1, "")];

/// the labels: a value with the set that it is said to be in
const LABELS: [&str; 3] = ["label_set", "label_dset", "label_in"];
const DOMAINS: [&str; 3] = ["dom_set", "dom_dset", "dom_in"];

/// the conditionals: their condition is a statement
const CONDITIONALS: [&str; 3] = ["⋔", "⋔ⱽ", "⋔Ω"];
const TRANSPARENT: [&str; 8] = ["prop", "decide", "code_rd", "propⱽ", "asⱽ", "truthⱽ", "decideⱽ", "vd"];

/// the relations of finite sets and definition sets, the number of their records, and the relation of set terms
const SET_REL: [(&str, usize, &str); 4] = [("⊆ˢ", 1, "⊆ᶜ"), ("⊆ᴰ", 1, "⊆ᶜ"), ("≐ᴰ", 1, "≐ᶜ"), ("≠ᴰ", 1, "≠ᶜ")];

/// the connectives of verdicts -> those of statements
const CONN_V: [(&str, &str); 5] = [("∧ⱽ", "∧"), ("∨ⱽ", "∨"), ("¬ⱽ", "¬"), ("⇒ⱽ", "⇒"), ("⇔ⱽ", "⇔")];

/// is no part of the class c open (the elements of an empty list)?  An open class cannot be written
fn is_known(c: &Ty) -> bool {
    matches!(c, Ty::K(_, a) if a.iter().all(is_known))
}

/// a connective: its operands are statements
fn connective(h: &str) -> bool {
    is_conn_o(h) || CONN_V.iter().any(|(a, b)| *a == h || *b == h)
}

/// the statements that a verdict makes
const EVALUATED: [&str; 4] = ["propⱽ", "refineᶜ", "∀ᴸ", "∃ᴸ"];

pub struct Quoter<'a> {
    c: &'a Checker,
    /// program symbol -> (params, body, declared class)
    defs: HashMap<String, (Vec<String>, Term, Ty)>,
    /// prelude symbol -> (params, body)
    prelude: HashMap<String, (Vec<String>, Term)>,
    free: Vec<(String, i64)>,
    /// definitions that contain a statement
    stmt: HashSet<String>,
    /// does a statement of the program mention a variable of class ℝ or ℂ?
    named: bool,
    /// the functions of the program, none of them recursive, that make a statement about a real or complex argument
    exact: HashSet<String>,
}

/// a variable that is bound around a term: the closed term that is its value, when that is known
type Values = HashMap<String, Option<Term>>;

const MAX_INLINE: usize = 20000;

/// t with the values of its variables; None when it mentions one whose value is not known
fn with_values(t: &Term, env: &Values) -> Term {
    match t {
        Term::Var(n) => match env.get(n) {
            Some(Some(v)) => v.clone(),
            _ => t.clone(),
        },
        Term::App(f, args) => Term::App(Box::new(with_values(f, env)), args.iter().map(|a| with_values(a, env)).collect()),
        Term::Lam(ps, b) => {
            let mut e = env.clone();
            for (p, _) in ps {
                e.insert(p.clone(), None);
            }
            Term::Lam(ps.clone(), Box::new(with_values(b, &e)))
        }
        Term::Asc(b, c) => Term::Asc(Box::new(with_values(b, env)), c.clone()),
        Term::Embed(ns, b) => Term::Embed(ns.clone(), Box::new(with_values(b, env))),
        Term::Quote(b, loc) => Term::Quote(Box::new(with_values(b, env)), loc.iter().filter(|(n, _)| !matches!(env.get(n), Some(Some(_)))).cloned().collect()),
        _ => t.clone(),
    }
}

/// does the term mention a variable that is bound around it?
fn open_in(t: &Term, env: &Values) -> bool {
    match t {
        Term::Var(n) => env.contains_key(n),
        Term::App(f, args) => open_in(f, env) || args.iter().any(|a| open_in(a, env)),
        Term::Lam(ps, b) => {
            if ps.iter().any(|(p, _)| env.contains_key(p)) {
                let mut e = env.clone();
                ps.iter().for_each(|(p, _)| {
                    e.remove(p);
                });
                return open_in(b, &e);
            }
            open_in(b, env)
        }
        Term::Asc(b, _) | Term::Embed(_, b) | Term::Quote(b, _) => open_in(b, env),
        _ => false,
    }
}

fn nodes(t: &Term) -> usize {
    match t {
        Term::App(f, args) => 1 + nodes(f) + args.iter().map(nodes).sum::<usize>(),
        Term::Lam(_, b) | Term::Asc(b, _) | Term::Embed(_, b) | Term::Quote(b, _) => 1 + nodes(b),
        _ => 1,
    }
}

pub fn names_in(t: &Term, out: &mut HashSet<String>) {
    match t {
        Term::Var(n) => {
            out.insert(n.clone());
        }
        Term::App(f, args) => {
            names_in(f, out);
            args.iter().for_each(|a| names_in(a, out));
        }
        Term::Lam(_, b) | Term::Asc(b, _) | Term::Embed(_, b) | Term::Quote(b, _) => names_in(b, out),
        _ => {}
    }
}

/// state: the doc 1 table (codes are given in order of first use) and the symbols whose definitions go into the table
pub struct QS {
    pub doc: Doc1,
    pub needed: Vec<String>,
    /// the evaluators: symbol (name or name‹class›) -> (function, the readers of its arguments, the writer of its result)
    pub natives: HashMap<String, (String, Vec<Term>, Term)>,
    /// … and the classes of its arguments, for the printer
    pub taken: HashMap<String, Vec<Option<Ty>>>,
    /// how many statements of other statements have a number
    pub made: u64,
}

fn digits(text: &str) -> Term {
    app("↓ᶻ", vec![Term::Num(text.to_string())])
}

fn nat(k: usize) -> Term {
    digits(&numeral(&to_digits(&(crate::bigint::Int::from_u64(k as u64), crate::bigint::Int::zero()))))
}

/// does the term contain a statement that a verdict makes, or one for every element of a list?
pub fn has_verdict(t: &Term) -> bool {
    match t {
        Term::App(f, args) => ["propⱽ", "∀ᴸ", "∃ᴸ"].iter().any(|h| **f == var(h)) || has_verdict(f) || args.iter().any(has_verdict),
        Term::Lam(_, b) => has_verdict(b),
        _ => false,
    }
}

pub fn has_quote(t: &Term) -> bool {
    match t {
        Term::Quote(..) => true,
        Term::Var(n) => n == "setbᴰ" || n == CODED || VIEWS.iter().any(|(v, _)| v == n),
        Term::App(f, args) => has_quote(f) || args.iter().any(has_quote),
        Term::Lam(_, b) => has_quote(b),
        _ => false,
    }
}

/// the variables around the statement in  truthⱽ φ
fn around(t: &Term) -> Loc {
    match t {
        Term::App(_, args) => args.first().map_or(vec![], around),
        Term::Quote(_, loc) => loc.clone(),
        _ => vec![],
    }
}

/// is there a statement with a variable of class ℝ or ℂ that is bound outside?
fn names_reals(c: &Checker, t: &Term) -> bool {
    match t {
        Term::Quote(b, loc) => loc.iter().any(|(_, k)| c.domain(k).map_or(false, |d| d <= 1)) || names_reals(c, b),
        Term::App(f, args) => names_reals(c, f) || args.iter().any(|a| names_reals(c, a)),
        Term::Lam(_, b) | Term::Asc(b, _) => names_reals(c, b),
        _ => false,
    }
}

/// statements of the program, resolved: (trusted, resolved statement)
pub fn mk_quoter<'a>(c: &'a Checker, sts: &[(bool, Option<&Stmt>)], d0: &Doc1) -> R<(Quoter<'a>, Doc1)> {
    let mut defs = HashMap::new();
    let mut prelude = HashMap::new();
    for (trusted, st) in sts {
        if let Some(Stmt::Def(n, ps, b)) = *st {
            if c.is_free(n) {
                continue;
            }
            if !*trusted {
                let cls = c.sigs.get(n).and_then(|v| v.first().cloned()).unwrap_or_else(|| kk("?"));
                defs.insert(n.clone(), (ps.clone(), b.clone(), cls));
            } else if UNFOLD.contains(&n.as_str()) {
                prelude.insert(n.clone(), (ps.clone(), b.clone()));
            }
        }
    }
    let free: Vec<(String, i64)> = c.free.iter().filter_map(|(n, k)| k.map(|k| (n.clone(), k))).collect();
    let mut d1 = d0.clone();
    for (n, _) in &free {
        d1.code(n, true)?;
    }
    let stmt: HashSet<String> = defs.iter().filter(|(_, (_, b, _))| has_quote(b)).map(|(n, _)| n.clone()).collect();
    let named = defs.values().any(|(_, b, _)| names_reals(c, b));
    // what each function of the program uses, directly or not
    let mut uses: HashMap<String, HashSet<String>> = defs
        .iter()
        .map(|(n, (_, b, _))| {
            let mut s = HashSet::new();
            names_in(b, &mut s);
            s.retain(|m| defs.contains_key(m));
            (n.clone(), s)
        })
        .collect();
    loop {
        let more: HashMap<String, HashSet<String>> =
            uses.iter().map(|(n, s)| (n.clone(), s.iter().flat_map(|m| uses[m].iter().cloned()).chain(s.iter().cloned()).collect())).collect();
        let done = more.iter().all(|(n, s)| s.len() == uses[n].len());
        uses = more;
        if done {
            break;
        }
    }
    let about: HashSet<&String> = defs.iter().filter(|(_, (_, b, _))| names_reals(c, b)).map(|(n, _)| n).collect();
    let exact = uses.iter().filter(|(n, s)| !s.contains(*n) && (about.contains(n) || s.iter().any(|m| about.contains(m)))).map(|(n, _)| n.clone()).collect();
    Ok((Quoter { c, defs, prelude, free, stmt, named, exact }, d1))
}

impl<'a> Quoter<'a> {
    fn code(&self, st: &mut QS, name: &str) -> R<Term> {
        let real = CONN_O.iter().chain(&CONN_V).find(|(a, _)| *a == name).map(|(_, b)| *b).unwrap_or(name);
        let b = st.doc.code(real, true)?;
        Ok(digits(&b[1..b.len() - 1]))
    }

    /// 𝔮ᵘ "l"  when the value of the name n of the program is the placeholder  unknown "l"  or this placeholder applied to arguments
    fn placeholder(&self, name: &str) -> Option<Term> {
        let mut n = name;
        let mut seen: Vec<&str> = Vec::new();
        while let Some((params, body, _)) = self.defs.get(n) {
            if !params.is_empty() || seen.contains(&n) {
                return None;
            }
            seen.push(n);
            let mut t = body;
            loop {
                match t {
                    Term::App(f, a) if **f == var("unknown") => return Some(app("𝔮ᵘ", a.clone())),
                    Term::App(f, _) => t = f,
                    Term::Var(m) => {
                        n = m;
                        break;
                    }
                    _ => return None,
                }
            }
        }
        None
    }

    fn need(&self, st: &mut QS, name: &str) {
        if (self.defs.contains_key(name) || self.prelude.contains_key(name) || st.natives.contains_key(name) || self.free.iter().any(|(n, _)| n == name))
            && !st.needed.iter().any(|n| n == name)
        {
            st.needed.push(name.to_string());
        }
    }

    fn is_value_class(&self, c0: Option<&Ty>) -> bool {
        match c0 {
            None => false,
            Some(c0) => {
                let c = self.c.norm(c0);
                match &c {
                    Ty::K(..) => c == bool_ty() || self.c.leq(&c, &num_ty()),
                    _ => false,
                }
            }
        }
    }

    fn has_rel(&self, t: &Term) -> bool {
        match t {
            Term::Quote(..) => true,
            Term::Var(n) => REL_R.contains(&n.as_str()) || is_conn_o(n) || self.stmt.contains(n),
            Term::App(f, args) => self.has_rel(f) || args.iter().any(|a| self.has_rel(a)),
            Term::Lam(_, b) => self.has_rel(b),
            _ => false,
        }
    }

    /// the code of a term.  ib: binders inside the quote (innermost last) with their classes; outer: classes of variables bound outside
    fn q(&self, st: &mut QS, t: &Term, ib: &[(String, Option<Ty>)], outer: &Loc, typed: bool) -> R<Term> {
        let names: Vec<&str> = ib.iter().map(|(n, _)| n.as_str()).collect();
        match t {
            Term::Quote(e, _) => self.formula(st, e, ib, outer, typed),
            Term::Chr(_) if typed => Ok(app("dt_gd", vec![var("charᴷ"), t.clone()])),
            Term::Str(_) if typed => Ok(app("dt_gd", vec![var("strᴷ"), t.clone()])),
            Term::Num(_) | Term::Chr(_) | Term::Str(_) => Ok(app("𝔮ⁿ", vec![t.clone()])),
            Term::Var(n) => {
                if let Some(idx) = names.iter().rposition(|m| *m == n.as_str()) {
                    return Ok(app("𝔮ᵛ", vec![nat(names.len() - idx)]));
                }
                if let Some(oc) = loc_lookup(outer, n) {
                    if let Some(leaf) = self.leaf(st, t, oc)? {
                        return Ok(leaf);
                    }
                    if self.c.is_prop(oc) || self.c.set_elem(oc).is_some() {
                        return Ok(self.foreign(st, app("code_rd", vec![t.clone()]), Some(n)));
                    }
                    if self.c.domain(oc).map_or(false, |k| k <= 1) {
                        // a real or complex argument is known by its name only
                        let cd = self.code(st, n)?;
                        return Ok(app("nm_gd", vec![t.clone(), app("𝔮ˢ", vec![cd])]));
                    }
                    let pos = outer.iter().position(|(m, _)| m == n).unwrap_or(0);
                    return Ok(app("𝔮ᵛ", vec![nat(names.len() + 1 + pos)]));
                }
                if self.free.iter().any(|(m, _)| m == n) {
                    self.need(st, n);
                    let cd = self.code(st, n)?;
                    return Ok(app("𝔮ˢ", vec![cd]));
                }
                if typed && n == "𝐔" {
                    return Ok(app("dt_gd", vec![var("verdictᴷ"), t.clone()]));
                }
                if typed
                    && !self.defs.contains_key(n)
                    && self.c.sigs.contains_key(n)
                    && self.c.sigs[n].iter().all(|s| self.is_value_class(Some(s)))
                {
                    return Ok(self.number(t, &self.c.sigs[n][0]));
                }
                if let Some((_, _, dcls)) = self.defs.get(n) {
                    if !self.stmt.contains(n) && !self.c.needs_free(n) {
                        if let Some(leaf) = self.leaf(st, t, dcls)? {
                            return Ok(leaf);
                        }
                    }
                }
                // a placeholder stands in the statement, not in the table: another statement does not demand it
                if let Some(hole) = self.placeholder(n) {
                    return Ok(hole);
                }
                self.need(st, n);
                let cd = self.code(st, n)?;
                Ok(app("𝔮ˢ", vec![cd]))
            }
            // a placeholder: no code, so whoever reads it demands it
            Term::App(f, a) if **f == var("unknown") => Ok(app("𝔮ᵘ", a.clone())),
            // (setb x φ) binds x: the code of φ is a λ-code
            Term::App(f, args) if (**f == var("setb") || QUANTIFY.iter().any(|q| **f == var(q))) && args.len() == 2 && self.binds(&args[0], &names) => {
                let s = match &args[0] {
                    Term::Var(s) => s,
                    _ => unreachable!(),
                };
                self.need(st, s);
                let mut inner = ib.to_vec();
                inner.push((s.clone(), self.c.sigs.get(s).and_then(|v| v.first().cloned())));
                let body = self.formula(st, &args[1], &inner, outer, typed)?;
                let head = self.q(st, f, ib, outer, typed)?;
                let cd = self.code(st, s)?;
                Ok(app("𝔮ᵃ", vec![app("𝔮ᵃ", vec![head, app("𝔮ˢ", vec![cd])]), app("𝔮ˡ", vec![body])]))
            }
            Term::App(f, args) => {
                if typed {
                    if self.evaluated(t, &names, outer) {
                        if **f == var("propⱽ") {
                            let s = self.written(st, &args[0], outer)?;
                            return Ok(self.foreign(st, s, None));
                        }
                        let made = self.quote_replace(st, t, outer)?;
                        return Ok(self.foreign(st, app("code_rd", vec![made]), None));
                    }
                    if let Term::Var(fn_) = &**f {
                        if TRANSPARENT.contains(&fn_.as_str()) && !names.contains(&fn_.as_str()) && !loc_member(outer, fn_) && args.len() == 1 {
                            return self.q(st, &args[0], ib, outer, typed);
                        }
                    }
                }
                if typed && !self.has_rel(t) {
                    let nameset: HashSet<String> = names.iter().map(|s| s.to_string()).collect();
                    if !free_in(t, &nameset) {
                        let mut both: HashSet<String> = loc_names(outer).into_iter().collect();
                        both.extend(nameset.iter().cloned());
                        if !self.c.mentions(t, &both) {
                            let mut loc: Loc = outer.clone();
                            for (n, mc) in ib {
                                loc_insert(&mut loc, n, mc.clone().unwrap_or(Ty::F));
                            }
                            if let Some(klass) = self.c.class_of(&loc, t) {
                                if let Some(leaf) = self.leaf(st, t, &klass)? {
                                    return Ok(leaf);
                                }
                            }
                        }
                    }
                }
                if let (true, Term::Var(h)) = (typed, &**f) {
                    if !names.contains(&h.as_str()) && !loc_member(outer, h) {
                        if let Some(done) = self.special(st, h, args, ib, outer)? {
                            return Ok(done);
                        }
                        let mut loc: Loc = outer.clone();
                        for (n, mc) in ib {
                            loc_insert(&mut loc, n, mc.clone().unwrap_or(Ty::F));
                        }
                        if let Some(symbol) = self.native(st, h, t, args.len(), &loc)? {
                            let cd = self.code(st, &symbol)?;
                            let mut out = app("𝔮ˢ", vec![cd]);
                            for a in args {
                                out = app("𝔮ᵃ", vec![out, self.argument(st, a, ib, outer)?]);
                            }
                            return Ok(out);
                        }
                    }
                }
                let mut out = self.q(st, f, ib, outer, typed)?;
                let parts = matches!(&**f, Term::Var(h) if typed && connective(h) && !names.contains(&h.as_str()) && !loc_member(outer, h));
                for a in args {
                    let qa = if parts { self.formula(st, a, ib, outer, typed)? } else { self.q(st, a, ib, outer, typed)? };
                    out = app("𝔮ᵃ", vec![out, qa]);
                }
                Ok(out)
            }
            Term::Lam(ps, b) => {
                let mut inner: Vec<(String, Option<Ty>)> = ib.to_vec();
                inner.extend(ps.iter().cloned());
                let mut o = self.q(st, b, &inner, outer, typed)?;
                for _ in ps {
                    o = app("𝔮ˡ", vec![o]);
                }
                Ok(o)
            }
            Term::Asc(..) | Term::Embed(..) => parse_err("a statement cannot be written as a code: asc"),
        }
    }

    /// the code of t in the place of a statement: a symbol of the class Verdict says there that it is true (vs_gd of lib/ground.imo does the
    /// same after a function is unfolded)
    fn formula(&self, st: &mut QS, t: &Term, ib: &[(String, Option<Ty>)], outer: &Loc, typed: bool) -> R<Term> {
        let mut s = t;
        while let Term::App(f, args) = s {
            match &**f {
                Term::Var(h) if TRANSPARENT.contains(&h.as_str()) && args.len() == 1 => s = &args[0],
                Term::Var(h) if typed && CONDITIONALS.contains(&h.as_str()) && args.len() == 3 => {
                    let parts = args.iter().map(|a| self.formula(st, a, ib, outer, true)).collect::<R<Vec<_>>>()?;
                    return Ok(app("apps", vec![app("𝔮ˢ", vec![var("ᶜ⋔")]), cons(parts)]));
                }
                _ => break,
            }
        }
        if *s == var("𝐔") {
            self.need(st, "𝐔");
            let cd = self.code(st, "𝐔")?;
            return Ok(app("𝔮ˢ", vec![cd]));
        }
        if typed && self.free_verdict(s, ib, outer) {
            if let Some(code) = self.equal(st, &kk("Verdict"), s, &var("𝐓"), ib, outer)? {
                return Ok(code);
            }
        }
        self.q(st, t, ib, outer, typed)
    }

    /// a symbol of the class Verdict
    fn free_verdict(&self, t: &Term, ib: &[(String, Option<Ty>)], outer: &Loc) -> bool {
        let n = match t {
            Term::Var(n) if self.free.iter().any(|(m, _)| m == n) => n,
            _ => return false,
        };
        let bound = ib.iter().rev().find(|(m, _)| m == n).and_then(|(_, c)| c.clone());
        let class = bound.or_else(|| if !loc_member(outer, n) { self.c.sigs.get(n).and_then(|v| v.first().cloned()) } else { None });
        class.map_or(false, |c| self.c.norm(&c) == kk("Verdict"))
    }

    /// a definition of the program in which every call of a function at closed arguments has the body of the function, whose statements are about
    /// the terms of the arguments and not about their names: a relation of two reals that is decided from the terms need not be from the names
    pub fn at_closed_arguments(&self, params: &[String], body: &Term) -> Term {
        if self.exact.is_empty() {
            return body.clone();
        }
        let env: Values = params.iter().map(|p| (p.clone(), None)).collect();
        self.inlined(body, &env, &mut nodes(body))
    }

    fn inlined(&self, t: &Term, env: &Values, size: &mut usize) -> Term {
        match t {
            Term::App(f, args) => {
                if let Term::Var(h) = &**f {
                    if !env.contains_key(h) {
                        if let (true, Some((ps, b, _))) = (self.exact.contains(h), self.defs.get(h)) {
                            let vals: Vec<Option<Term>> = args.iter().map(|a| Some(with_values(a, env)).filter(|v| !open_in(v, env))).collect();
                            let grown = *size + nodes(b) + vals.iter().flatten().map(nodes).sum::<usize>();
                            if args.len() >= ps.len() && vals.iter().take(ps.len()).any(|v| v.is_some()) && grown <= MAX_INLINE {
                                *size = grown;
                                let inner: Values = ps.iter().cloned().zip(vals).collect();
                                let classes = self.defs.get(h).map_or(vec![], |d| chain(&d.2).0);
                                let class = |i: usize| classes.get(i).filter(|c| !has_var(c)).cloned();
                                let fun = Term::Lam(ps.iter().enumerate().map(|(i, p)| (p.clone(), class(i))).collect(), Box::new(self.inlined(b, &inner, size)));
                                return Term::App(Box::new(fun), args.iter().map(|a| self.inlined(a, env, size)).collect());
                            }
                        }
                        if let (true, [.., _, _, _]) = (h == "label_in" || h == "dom_in", args.as_slice()) {
                            // the guard at the term of the argument
                            let v = with_values(&args[4], env);
                            let member = match &args[2] {
                                Term::Lam(ps, _) if !open_in(&v, env) => Some(Term::Lam(
                                    ps.clone(),
                                    Box::new(app("truthⱽ", vec![Term::Quote(
                                        Box::new(app("∈ᶜ", vec![v, with_values(&args[3], env)])),
                                        match &args[2] {
                                            Term::Lam(_, b) => around(b).into_iter().filter(|(n, _)| !matches!(env.get(n), Some(Some(_)))).collect(),
                                            _ => vec![],
                                        },
                                    )])),
                                )),
                                _ => None,
                            };
                            let mut out: Vec<Term> = args.iter().map(|a| self.inlined(a, env, size)).collect();
                            if let Some(m) = member {
                                out[2] = m;
                            }
                            return Term::App(f.clone(), out);
                        }
                    }
                }
                Term::App(Box::new(self.inlined(f, env, size)), args.iter().map(|a| self.inlined(a, env, size)).collect())
            }
            Term::Lam(ps, b) => {
                let mut e = env.clone();
                for (p, _) in ps {
                    e.insert(p.clone(), None);
                }
                Term::Lam(ps.clone(), Box::new(self.inlined(b, &e, size)))
            }
            Term::Quote(..) => with_values(t, env),
            _ => t.clone(),
        }
    }

    /// the code of a statement that is made elsewhere: the named numbers in it are not those of this statement
    fn foreign(&self, st: &mut QS, code: Term, from: Option<&str>) -> Term {
        if !self.named {
            return code;
        }
        let key = match from.map(|n| self.code(st, n)) {
            Some(Ok(cd)) => app("𝔮ˢ", vec![cd]),
            _ => {
                st.made += 1;
                app("𝔮ⁿ", vec![Term::Num(numeral(&to_digits(&(crate::bigint::Int::from_u64(st.made), crate::bigint::Int::zero()))))])
            }
        };
        app("cq_gd", vec![key, code])
    }

    /// a closed term of a number class or of 𝔹 as a leaf
    fn number(&self, t: &Term, c: &Ty) -> Term {
        app(if self.c.norm(c) == bool_ty() { "tb_gd" } else { "𝔮ⁿ" }, vec![t.clone()])
    }

    /// a closed term of class c as a leaf of a statement: a number, a truth value, a literal, or a list or pair of such; None for any other class
    fn leaf(&self, _st: &mut QS, t: &Term, c: &Ty) -> R<Option<Term>> {
        if self.is_value_class(Some(c)) && self.c.norm(c) != kk("𝕮") {
            return Ok(Some(self.number(t, c)));
        }
        if chain_of(t).is_some() || matches!(t, Term::App(f, _) if **f == var("⊗")) {
            return Ok(None); // written out: its parts are leaves
        }
        Ok(match self.writer(c) {
            Some(w) if self.c.norm(c) != kk("Verdict") => Some(app("▶", vec![Term::App(Box::new(w), vec![t.clone()])])),
            _ => None,
        })
    }

    /// the function that writes a value of class c as the code of a term (lib/ground.imo): (⊤, code), or (⊥, _) for an undetermined verdict
    fn writer(&self, c: &Ty) -> Option<Term> {
        let c = self.c.norm(c);
        if c == bool_ty() {
            return Some(var("wb_gd"));
        }
        if self.c.domain(&c).map_or(false, |k| k > 1) {
            return Some(var("wn_gd"));
        }
        match &c {
            Ty::K(n, _) if n == "Verdict" => Some(var("wv_gd")),
            Ty::K(n, a) if n == "𝔏" && a.len() == 1 && a[0] != kk("𝕮") => self.writer(&a[0]).map(|w| app("wl_gd", vec![w])),
            Ty::K(n, a) if n == "𝔓" && a.len() == 2 => Some(app("wp_gd", vec![self.writer(&a[0])?, self.writer(&a[1])?])),
            _ if self.c.datum(&c) => self.c.record(&c).ok().map(|r| app("wd_gd", vec![r])),
            _ => None,
        }
    }

    /// has t no parameter and no variable of the binders inside the statement?
    fn closed(&self, t: &Term, ib: &[(String, Option<Ty>)], outer: &Loc) -> bool {
        let mut both: HashSet<String> = ib.iter().map(|(n, _)| n.clone()).collect();
        !self.has_rel(t) && !free_in(t, &both) && {
            both.extend(loc_names(outer));
            !self.c.mentions(t, &both)
        }
    }

    fn scope(&self, ib: &[(String, Option<Ty>)], outer: &Loc) -> Loc {
        let mut loc: Loc = outer.clone();
        for (n, mc) in ib {
            loc_insert(&mut loc, n, mc.clone().unwrap_or(Ty::F));
        }
        loc
    }

    /// the function that reads an argument of class c from the code of a closed term (lib/ground.imo); None for rv_gd, which reads numbers, truth values,
    /// literals, known values, and lists and pairs of them
    fn reader(&self, c: &Ty) -> Option<Term> {
        let plain = |r: Option<Term>| r.unwrap_or_else(|| var("rv_gd"));
        match &self.c.norm(c) {
            Ty::K(n, _) if n == "Verdict" => Some(var("rw_gd")),
            Ty::K(n, _) if n == "Ω" => Some(var("rs_gd")),
            Ty::K(n, a) if n == "→" && a.len() == 2 => {
                let w = if has_var(&a[0]) { None } else { self.writer(&a[0]) };
                Some(app("rf_gd", vec![w.unwrap_or_else(|| var("wk_gd")), plain(self.reader(&a[1]))]))
            }
            Ty::K(n, a) if n == "𝔏" && a.len() == 1 => self.reader(&a[0]).map(|r| app("rl_gd", vec![r])),
            Ty::K(n, a) if n == "𝔓" && a.len() == 2 => {
                let (x, y) = (self.reader(&a[0]), self.reader(&a[1]));
                if x.is_none() && y.is_none() { None } else { Some(app("rp_gd", vec![plain(x), plain(y)])) }
            }
            _ => None,
        }
    }

    /// the symbol that the application t = (h …) of a function with an evaluator is written with: h, or h‹C› when the class C of its value or a class
    /// that says how an argument is read is not the same at every use.  None for a function that lib/prove.imo knows, and for one whose value is no number, truth value, verdict or literal
    fn native(&self, st: &mut QS, h: &str, t: &Term, n: usize, loc: &Loc) -> R<Option<String>> {
        let sigs = match self.c.sigs.get(h) {
            Some(s) if n > 0 && !self.free.iter().any(|(m, _)| m == h) && !self.stmt.contains(h) => s,
            _ => return Ok(None),
        };
        if self.c.sigs.contains_key(&format!("ᶜ{}", h)) || CONN_V.iter().chain(&CONN_O).any(|(a, _)| *a == h) || self.prelude.contains_key(h) {
            return Ok(None);
        }
        if self.defs.contains_key(h) && self.c.needs_free(h) {
            return Ok(None);
        }
        let result = |s: &Ty| {
            let (ps, r) = chain(s);
            if ps.len() >= n { Some(mk_chain(&ps[n..], r)) } else { None }
        };
        let one = match sigs.as_slice() {
            [s] => result(s).filter(|r| !has_var(r)),
            _ => None,
        };
        let own = match sigs.as_slice() {
            [s] => Some(chain(s).0).filter(|ps| ps.len() >= n && !ps[..n].iter().any(has_var)),
            _ => None,
        };
        let (mut symbol, class) = match one {
            Some(c) => (h.to_string(), c),
            None => match self.c.class_of(loc, t) {
                Some(c) if !has_var(&c) => (format!("{}‹{}›", h, show_type(&self.c.norm(&c))), c),
                _ => return Ok(None),
            },
        };
        let w = match self.writer(&class) {
            Some(w) => w,
            None => return Ok(None),
        };
        let classes: Vec<Option<Ty>> = match (&own, t) {
            (Some(ps), _) => ps[..n].iter().cloned().map(Some).collect(),
            (None, Term::App(_, args)) => args.iter().map(|a| self.c.class_of(loc, a)).collect(),
            _ => vec![None; n],
        };
        let readers: Vec<Option<Term>> = classes.iter().map(|k| k.as_ref().and_then(|k| self.reader(k))).collect();
        if own.is_none() && readers.iter().any(|r| r.is_some()) {
            let mut parts: Vec<String> = classes
                .iter()
                .zip(&readers)
                .map(|(k, r)| k.as_ref().filter(|_| r.is_some()).map_or("_".to_string(), |k| show_type(&self.c.norm(k))))
                .collect();
            parts.push(show_type(&self.c.norm(&class)));
            symbol = format!("{}‹{}›", h, parts.join(" → "));
        }
        if !st.natives.contains_key(&symbol) {
            st.natives.insert(symbol.clone(), (h.to_string(), readers.into_iter().map(|r| r.unwrap_or_else(|| var("rv_gd"))).collect(), w));
            st.taken.insert(symbol.clone(), classes);
        }
        self.need(st, &symbol);
        Ok(Some(symbol))
    }

    /// an argument of a function with an evaluator: a closed one that is no number and no literal is a known value with the code of its term
    fn argument(&self, st: &mut QS, a: &Term, ib: &[(String, Option<Ty>)], outer: &Loc) -> R<Term> {
        let code = match self.q(st, a, ib, outer, true) {
            Ok(c) => c,
            Err(e) if !self.closed(a, ib, outer) => return Err(e),
            Err(_) => app("𝔮ˢ", vec![var("ᶜknown")]),
        };
        let written = matches!(&code, Term::App(f, _) if ["𝔮ⁿ", "tb_gd", "dt_gd", "▶", "𝔮ᵛ"].iter().any(|w| **f == var(w)));
        if written || !self.closed(a, ib, outer) || chain_of(a).is_some() || matches!(a, Term::App(f, _) if **f == var("⊗")) {
            return Ok(code);
        }
        Ok(app("kn_gd", vec![a.clone(), code]))
    }

    /// the terms whose code is not the application of a symbol: equalities in a class of codes, memberships, conditionals, labels
    fn special(&self, st: &mut QS, h: &str, args: &[Term], ib: &[(String, Option<Ty>)], outer: &Loc) -> R<Option<Term>> {
        if let Some((_, k, positive)) = EQUAL.iter().find(|(n, k, _)| *n == h && args.len() == k + 2) {
            let (a, b) = (&args[*k], &args[k + 1]);
            let loc = self.scope(ib, outer);
            // a statement and a verdict are compared as verdicts
            let verdicts = if *k == 1 && args[0] == var("verdictᴷ") { Some(kk("Verdict")) } else { None };
            if let Some(c) = verdicts.or_else(|| self.c.class_of(&loc, a).filter(|c| *c != Ty::F)).or_else(|| self.c.class_of(&loc, b)) {
                if let Some(e) = self.equal(st, &c, a, b, ib, outer)? {
                    return Ok(Some(if *positive { e } else { app("un_sv", vec![var("ᶜ¬"), e]) }));
                }
            }
            return Ok(None);
        }
        if ["≐", "≠"].contains(&h) && args.len() == 2 && args.iter().any(|a| self.about_characters(a, ib, outer)) {
            let loc = self.scope(ib, outer);
            let ch = kk("𝕮");
            if args.iter().all(|a| self.c.class_of(&loc, a).map_or(false, |c| self.c.norm(&c) == ch)) {
                let e = self.equal(st, &ch, &args[0], &args[1], ib, outer)?;
                return Ok(e.map(|e| if h == "≐" { e } else { app("un_sv", vec![var("ᶜ¬"), e]) }));
            }
        }
        if self.c.sigs.contains_key(&format!("ᶜ{}", h)) && args.iter().any(|a| self.about_characters(a, ib, outer)) {
            // a character among numbers is its number, ord(c)
            let loc = self.scope(ib, outer);
            let ch = kk("𝕮");
            let is_char = |a: &Term| self.c.class_of(&loc, a).map_or(false, |c| self.c.norm(&c) == ch);
            let numeric = self.c.sigs[h].iter().any(|s| chain(s).0.iter().any(|p| self.c.domain(p).is_some()));
            if numeric && args.iter().any(is_char) {
                let mut out = app("𝔮ˢ", vec![self.code(st, h)?]);
                for a in args {
                    let qa = if !is_char(a) {
                        self.q(st, a, ib, outer, true)?
                    } else if self.closed(a, ib, outer) {
                        app("𝔮ⁿ", vec![a.clone()])
                    } else {
                        self.q(st, &app("ord", vec![a.clone()]), ib, outer, true)?
                    };
                    out = app("𝔮ᵃ", vec![out, qa]);
                }
                return Ok(Some(out));
            }
        }
        let member = match (h, args) {
            ("∈ˢ", [_, t, s]) | ("∈ᴰ", [t, s]) => Some((t, s)),
            _ => None,
        };
        if let Some((t, s)) = member {
            return match self.set_code(st, s, ib, outer)? {
                Some(sc) => Ok(Some(app("bi_sv", vec![var("ᶜ∈ᶜ"), self.q(st, t, ib, outer, true)?, sc]))),
                None => Ok(None),
            };
        }
        if let (true, [.., s, t]) = (LABELS.contains(&h), args) {
            // a labelled value is the value when it is in the set, and else no value
            return match self.set_code(st, s, ib, outer)? {
                Some(sc) => {
                    let value = self.q(st, t, ib, outer, true)?;
                    let holds = app("bi_sv", vec![var("ᶜ∈ᶜ"), value.clone(), sc]);
                    let none = app("𝔮ˢ", vec![self.code(st, "undefᴷ")?]);
                    Ok(Some(app("apps", vec![app("𝔮ˢ", vec![var("ᶜ⋔")]), cons(vec![holds, value, none])])))
                }
                None => Ok(None),
            };
        }
        if let (Some((_, k, op)), true) = (SET_REL.iter().find(|(n, k, _)| *n == h && args.len() == k + 2), args.len() >= 2) {
            return match (self.set_code(st, &args[*k], ib, outer)?, self.set_code(st, &args[k + 1], ib, outer)?) {
                (Some(a), Some(b)) => Ok(Some(app("bi_sv", vec![digits(&self.ordinal(st, op)?), a, b]))),
                _ => Ok(None),
            };
        }
        if h == "setbᴰ" || SET_OPS.iter().any(|(n, k, op)| *n == h && op.is_empty() && args.len() == k + 1) {
            return self.set_code(st, &app(h, args.to_vec()), ib, outer);
        }
        if let (true, [.., s, t, value]) = (DOMAINS.contains(&h), args) {
            // the value of a function at an argument that is in its domain, and else no value
            return match self.set_code(st, s, ib, outer)? {
                Some(sc) => {
                    let holds = app("bi_sv", vec![var("ᶜ∈ᶜ"), self.q(st, t, ib, outer, true)?, sc]);
                    let value = self.q(st, value, ib, outer, true)?;
                    let none = app("𝔮ˢ", vec![self.code(st, "undefᴷ")?]);
                    Ok(Some(app("apps", vec![app("𝔮ˢ", vec![var("ᶜ⋔")]), cons(vec![holds, value, none])])))
                }
                None => Ok(None),
            };
        }
        if CONDITIONALS.contains(&h) && args.len() >= 3 {
            let mut parts = vec![self.formula(st, &args[0], ib, outer, true)?];
            for a in &args[1..] {
                parts.push(self.q(st, a, ib, outer, true)?);
            }
            return Ok(Some(app("apps", vec![app("𝔮ˢ", vec![var("ᶜ⋔")]), cons(parts)])));
        }
        Ok(None)
    }

    /// does a character occur in the term?
    fn about_characters(&self, t: &Term, ib: &[(String, Option<Ty>)], outer: &Loc) -> bool {
        match t {
            Term::Chr(_) => true,
            Term::Var(n) => {
                let bound = ib.iter().rev().find(|(m, _)| m == n).map(|(_, c)| c.clone()).unwrap_or_else(|| loc_lookup(outer, n).cloned());
                let class = bound.or_else(|| self.c.sigs.get(n).and_then(|v| v.first().cloned()));
                class.map_or(false, |c| mentions_class(&self.c.norm(&c), "𝕮"))
            }
            Term::App(f, args) => self.about_characters(f, ib, outer) || args.iter().any(|a| self.about_characters(a, ib, outer)),
            Term::Lam(_, b) | Term::Quote(b, _) => self.about_characters(b, ib, outer),
            _ => false,
        }
    }

    /// a == b in the class c, as the code of a statement; None when it is the application of the equality of the class to two open terms
    fn equal(&self, st: &mut QS, c: &Ty, a: &Term, b: &Term, ib: &[(String, Option<Ty>)], outer: &Loc) -> R<Option<Term>> {
        let c = self.c.norm(c);
        let two = |op: &str, x: Term, y: Term| app("bi_sv", vec![var(op), x, y]);
        if c == bool_ty() {
            return Ok(Some(two("ᶜ⇔", self.q(st, a, ib, outer, true)?, self.q(st, b, ib, outer, true)?)));
        }
        if self.c.domain(&c).is_some() {
            return Ok(Some(two("ᶜ≐", self.q(st, a, ib, outer, true)?, self.q(st, b, ib, outer, true)?)));
        }
        if let Ty::K(n, _) = &c {
            if n == "Set" || n == "Dset" {
                if let (Some(x), Some(y)) = (self.set_code(st, a, ib, outer)?, self.set_code(st, b, ib, outer)?) {
                    return Ok(Some(app("bi_sv", vec![digits(&self.ordinal(st, "≐ᶜ")?), x, y])));
                }
            }
        }
        // two lists, or two pairs, that are written out: part by part
        let parts = match (&c, chain_of(a), chain_of(b)) {
            (Ty::K(n, d), Some(x), Some(y)) if n == "𝔏" => {
                if x.len() != y.len() {
                    return Ok(Some(var("fl_sv")));
                }
                Some(x.into_iter().zip(y).map(|(p, q)| (d[0].clone(), p.clone(), q.clone())).collect::<Vec<_>>())
            }
            (Ty::K(n, d), _, _) if n == "𝔓" => match (a, b) {
                (Term::App(f, x), Term::App(g, y)) if **f == var("⊗") && **g == var("⊗") => {
                    Some(vec![(d[0].clone(), x[0].clone(), y[0].clone()), (d[1].clone(), x[1].clone(), y[1].clone())])
                }
                _ => None,
            },
            _ => None,
        };
        if let Some(parts) = parts {
            let mut all = vec![];
            for (d, x, y) in &parts {
                match self.equal(st, d, x, y, ib, outer)? {
                    Some(e) => all.push(e),
                    None => return Ok(None),
                }
            }
            return Ok(Some(app("andl_sv", vec![cons(all)])));
        }
        if !self.c.datum(&c) {
            return Ok(None);
        }
        let r = match self.c.record(&c) {
            Ok(r) => r,
            Err(_) => return Ok(None),
        };
        let open = |t: &Term| matches!(t, Term::Quote(..)) || !self.closed(t, ib, outer);
        let spelled = |t: &Term| chain_of(t).is_some() || matches!(t, Term::App(f, _) if **f == var("⊗"));
        if open(a) && open(b) && (spelled(a) || spelled(b)) {
            return Ok(None);
        }
        let mut side = |t: &Term| if open(t) { self.q(st, t, ib, outer, true) } else { Ok(app("dt_gd", vec![r.clone(), t.clone()])) };
        let (x, y) = (side(a)?, side(b)?);
        let opaque = {
            let symbol = "≐ⱽ".to_string();
            st.natives.entry(symbol.clone()).or_insert((symbol.clone(), vec![var("rv_gd"); 3], var("wv_gd")));
            self.need(st, &symbol);
            app("𝔮ˢ", vec![self.code(st, &symbol)?])
        };
        if self.faithful(&c) {
            return Ok(Some(two("ᶜ≐", x, y)));
        }
        Ok(Some(app("eqc_gd", vec![r, app("𝔮ˢ", vec![var("ᶜ≐")]), opaque, x, y])))
    }

    /// a class whose equality is known to be that of the codes; for any other class the record says it when the program runs
    fn faithful(&self, c: &Ty) -> bool {
        match self.c.norm(c) {
            Ty::K(n, a) => ["𝕮", "𝔏", "𝔓", "Zmod", "Set", "Param", "ℤ²", "ℕ²", "𝔒", "ℕ", "ℤ", "ℚ", "ℤ[i]", "ℚ[i]", "𝔹", "Verdict"].contains(&n.as_str()) && a.iter().all(|x| matches!(x, Ty::K(m, _) if is_static(m)) || self.faithful(x)),
            _ => false,
        }
    }

    /// the code of a set (a finite set, a definition set or a set over a number class) as a term of lib/sets.imo, whose elements the engine knows; None when
    /// the set is open and not written with these operations
    fn set_code(&self, st: &mut QS, s: &Term, ib: &[(String, Option<Ty>)], outer: &Loc) -> R<Option<Term>> {
        let loc = self.scope(ib, outer);
        if let Term::Quote(e, _) = s {
            return Ok(Some(self.q(st, e, ib, outer, true)?));
        }
        if let Term::App(f, args) = s {
            if let Term::Var(h) = &**f {
                match (h.as_str(), args.as_slice()) {
                    ("setbᴰ", [_, _, _, _, Term::Var(x), phi]) => {
                        self.need(st, x);
                        let k = self.code(st, x)?;
                        let phi = match phi {
                            Term::Quote(b, _) => b,
                            other => other,
                        };
                        let body = self.q(st, phi, ib, outer, true)?;
                        return Ok(Some(app("bi_sv", vec![var("ᶜsetb"), app("𝔮ˢ", vec![k.clone()]), app("cl_st", vec![k, body])])));
                    }
                    ("to_set", [_, xs]) => {
                        if let Some(xs) = chain_of(xs) {
                            let mut all = vec![];
                            for x in xs {
                                all.push(self.q(st, x, ib, outer, true)?);
                            }
                            return Ok(Some(app("en₂_gd", vec![cons(all)])));
                        }
                    }
                    _ => {
                        if let Some((_, k, op)) = SET_OPS.iter().find(|(n, k, _)| *n == h && args.len() > *k) {
                            let mut parts = vec![];
                            for a in &args[*k..] {
                                match self.set_code(st, a, ib, outer)? {
                                    Some(c) => parts.push(c),
                                    None => return Ok(None),
                                }
                            }
                            return Ok(Some(match (op.is_empty(), parts.len()) {
                                (true, _) => parts.remove(0),
                                (_, 1) => app("un_sv", vec![digits(&self.ordinal(st, op)?), parts.remove(0)]),
                                _ => app("bi_sv", vec![digits(&self.ordinal(st, op)?), parts.remove(0), parts.remove(0)]),
                            }));
                        }
                    }
                }
            }
        }
        if let Term::Var(n) = s {
            if let (None, Some((ps, body, _))) = (loc_lookup(&loc, n), self.defs.get(n)) {
                if ps.is_empty() && (self.c.needs_free(n) || matches!(body, Term::App(f, _) if **f == var("setbᴰ"))) {
                    let body = body.clone();
                    return self.set_code(st, &body, &[], &vec![]);
                }
            }
        }
        let c = match self.c.class_of(&loc, s) {
            Some(c) => self.c.norm(&c),
            None => return Ok(None),
        };
        if self.c.set_elem(&c).is_some() {
            return Ok(Some(self.q(st, s, ib, outer, true)?));
        }
        if !self.closed(s, ib, outer) {
            return Ok(None);
        }
        Ok(match &c {
            Ty::K(n, a) if n == "Set" && a.len() == 1 => {
                let r = match self.c.record(&a[0]) {
                    Ok(r) => r,
                    Err(_) => return Ok(None),
                };
                Some(app(if self.c.domain(&a[0]).is_some() { "cls_enum" } else { "es_gd" }, vec![r, s.clone()]))
            }
            Ty::K(n, a) if n == "𝔏" && a.len() == 1 => self.writer(&c).map(|w| app("un_sv", vec![var("ᶜenum"), app("▶", vec![Term::App(Box::new(w), vec![s.clone()])])])),
            Ty::K(n, a) if n == "Dset" && a.len() == 1 => {
                let r = match self.c.record(&a[0]) {
                    Ok(r) => r,
                    Err(_) => return Ok(None),
                };
                st.natives.entry("∈ᴰ".to_string()).or_insert(("∈ᴰ".to_string(), vec![var("rv_gd"); 2], var("wv_gd")));
                self.need(st, "∈ᴰ");
                let k = self.code(st, "∈ᴰ")?;
                let named = match self.q(st, s, ib, outer, true) {
                    Ok(c) => c,
                    Err(_) => app("𝔮ˢ", vec![var("ᶜknown")]),
                };
                let body = app("bi_sv", vec![k, app("𝔮ᵛ", vec![nat(1)]), app("kn_gd", vec![s.clone(), named])]);
                let guarded = app("bi_sv", vec![var("ᶜsetb"), app("𝔮ˢ", vec![var("ᶜelt")]), app("𝔮ˡ", vec![body])]);
                Some(app("ds_gd", vec![r, s.clone(), guarded]))
            }
            _ => None,
        })
    }

    fn ordinal(&self, st: &mut QS, name: &str) -> R<String> {
        let b = st.doc.code(name, true)?;
        Ok(b[1..b.len() - 1].to_string())
    }

    /// is t a statement whose value is found by evaluation (a verdict made a statement) and does not depend on a symbol?  Then it is evaluated in front of
    /// the statement around it
    fn evaluated(&self, t: &Term, names: &[&str], outer: &Loc) -> bool {
        match t {
            Term::App(f, _) => {
                matches!(&**f, Term::Var(h) if EVALUATED.contains(&h.as_str()))
                    && !free_in(t, &names.iter().map(|s| s.to_string()).collect())
                    && !self.c.mentions(t, &loc_names(outer).into_iter().collect())
            }
            _ => false,
        }
    }

    fn binds(&self, t: &Term, names: &[&str]) -> bool {
        matches!(t, Term::Var(s) if self.free.iter().any(|(m, _)| m == s) && !names.contains(&s.as_str()))
    }

    fn definition_code(&self, st: &mut QS, name: &str) -> R<Term> {
        if let Some((_, k)) = self.free.iter().find(|(n, _)| n == name) {
            let cd = self.code(st, "𝔲")?;
            let number = |k: u64| app("𝔮ⁿ", vec![Term::Num(numeral(&to_digits(&(crate::bigint::Int::from_u64(k), crate::bigint::Int::zero()))))]);
            let mut out = app("𝔮ᵃ", vec![app("𝔮ˢ", vec![cd]), number(*k as u64)]);
            if *k == 8 {
                // the record of its class, and the number of the values when it is known to be small
                let c = self.c.sigs.get(name).and_then(|v| v.first().cloned()).unwrap_or(Ty::F);
                let r = self.c.record(&c).unwrap_or_else(|_| var("∅ᴷ"));
                let size = match number(self.c.size(&c).unwrap_or(0)) {
                    Term::App(_, mut a) => a.remove(0),
                    other => other,
                };
                out = app("𝔮ᵃ", vec![out, app("𝔮ⁿ", vec![app("⊗", vec![r, size])])]);
            }
            if let Some((_, set)) = self.c.guards.get(name).cloned() {
                if let Some(s) = self.set_code(st, &set, &[], &vec![])? {
                    if *k != 8 {
                        out = app("𝔮ᵃ", vec![out, number(0)]);
                    }
                    out = app("𝔮ᵃ", vec![out, s]);
                }
            }
            return Ok(out);
        }
        if let Some((f, readers, w)) = st.natives.get(name).cloned() {
            // a function that only gives a value another class (from_C of a class declaration) keeps its name
            let renames = self.defs.get(&f).map_or(false, |d| matches!(&d.1, Term::App(h, _) if **h == var("asᴰ")));
            let body = if self.defs.contains_key(&f) && !renames { self.written_definition(st, &f)? } else { var("nx_gd") };
            let readers = readers.into_iter().rev().fold(var("⊘"), |l, r| app("∷", vec![r, l]));
            let classes = st.taken.get(name).cloned().unwrap_or_default();
            let mut function = var(&f);
            if classes.iter().flatten().any(|c| matches!(self.c.norm(c), Ty::K(n, _) if n == "→")) {
                // it takes a function: with the classes of its arguments, which the printer needs
                let ps: Vec<(String, Option<Ty>)> = classes.into_iter().enumerate().map(|(i, c)| (format!("ξ{}", undigit(&(i + 1).to_string())), c.filter(is_known))).collect();
                let args = ps.iter().map(|(x, _)| var(x)).collect();
                function = Term::Lam(ps, Box::new(app(&f, args)));
            }
            return Ok(app("nat_gd", vec![readers, w, function, body]));
        }
        self.written_definition(st, name)
    }

    /// the code of the definition of a name of the program, or of one of the functions of lib/prove.imo that a proof unfolds
    fn written_definition(&self, st: &mut QS, name: &str) -> R<Term> {
        if let Some((params, body, cls)) = self.defs.get(name) {
            let mut ps: Vec<(String, Option<Ty>)> = vec![];
            let mut cl = cls.clone();
            for p in params {
                match self.c.norm(&cl) {
                    Ty::K(_, a) if a.len() == 2 => {
                        ps.push((p.clone(), Some(a[0].clone())));
                        cl = a[1].clone();
                    }
                    _ => {
                        ps.push((p.clone(), None));
                        cl = Ty::F;
                    }
                }
            }
            let mut out = self.q(st, body, &ps, &vec![], true)?;
            for _ in params {
                out = app("𝔮ˡ", vec![out]);
            }
            return Ok(out);
        }
        if let Some((params, body)) = self.prelude.get(name) {
            let ps: Vec<(String, Option<Ty>)> = params.iter().map(|p| (p.clone(), None)).collect();
            let mut out = self.q(st, body, &ps, &vec![], false)?;
            for _ in params {
                out = app("𝔮ˡ", vec![out]);
            }
            return Ok(out);
        }
        parse_err(format!("no definition for {} to write as a code", name))
    }

    /// is the quoted term a set (class Cls D), not a statement?
    fn is_set_term(&self, t: &Term) -> bool {
        match t {
            Term::App(f, _) => match &**f {
                Term::Var(h) if SETS.contains(&h.as_str()) => !SET_RELATIONS.contains(&h.as_str()),
                Term::Var(h) => self.defs.get(h).map_or(false, |(_, _, c)| self.c.set_elem(&chain(c).1).is_some()),
                _ => false,
            },
            _ => false,
        }
    }

    /// (f ε⌜⌝), or (f′ SYSTEM ε⌜⌝) when the program installs a system and f depends on it
    fn with_table(&self, f: &str) -> (&'static str, Vec<Term>) {
        let table = var(ENV_NAME);
        match (&self.c.system, UNDER.iter().find(|(n, _)| *n == f)) {
            (Some((s, _)), Some((_, under))) => (under, vec![var(s), table]),
            (_, known) => (known.map(|x| x.0).or_else(|| VIEWS.iter().find(|(_, v)| *v == f).map(|x| x.1)).unwrap_or(""), vec![table]),
        }
    }

    /// replace every statement φ by  simplify′ ε⌜⌝ ⌜φ⌝, every set S by  set′ ε⌜⌝ ⌜S⌝
    /// the statement that a verdict v without a symbol makes: true or false when it is decided, else the statement that is written (docs/spec
    /// Definition 13.4: a search whose budget does not decide it is a neutral term); a value, as `undetermined`, is no statement
    fn written(&self, st: &mut QS, v: &Term, loc: &Loc) -> R<Term> {
        let code = self.q(st, v, &[], loc, true).ok().filter(|c| !matches!(c, Term::App(f, _) if **f == var("dt_gd")));
        let made = self.quote_replace(st, v, loc)?;
        Ok(match code {
            Some(code) => app("writtenⱽ", vec![made, code]),
            None => app("code_rd", vec![app("propⱽ", vec![made])]),
        })
    }

    /// the term with every statement φ replaced by  simplify′ ε⌜⌝ ⌜φ⌝, every set S by  set′ ε⌜⌝ ⌜S⌝.  loc: the classes of the variables around t
    pub fn quote_replace(&self, st: &mut QS, t: &Term, loc: &Loc) -> R<Term> {
        match t {
            Term::App(f, args) if **f == var("propⱽ") && args.len() == 1 && !self.c.mentions(&args[0], &loc_names(loc).into_iter().collect()) => {
                let s = self.written(st, &args[0], loc)?;
                if let Term::App(h, a) = &s {
                    if **h == var("code_rd") {
                        return Ok(a[0].clone());
                    }
                }
                let (f, mut all) = self.with_table("simplify′");
                all.push(s);
                Ok(app(f, all))
            }
            Term::App(f, args) if **f == var("∀ᴸ") || **f == var("∃ᴸ") => {
                let args = args.iter().map(|a| self.quote_replace(st, a, loc)).collect::<R<Vec<_>>>()?;
                let (g, mut all) = self.with_table("simplify′");
                all.push(app("code_rd", vec![Term::App(f.clone(), args)]));
                Ok(app(g, all))
            }
            Term::Quote(e, loc) => {
                let cd = self.formula(st, e, &[], loc, true)?;
                let (f, mut args) = self.with_table(if self.is_set_term(e) { "set′" } else { "simplify′" });
                args.push(cd);
                Ok(app(f, args))
            }
            Term::App(f, args) if **f == var(CODED) => {
                // a set about a parameter is printed as its set term (docs/spec Definition 13.3)
                match self.set_code(st, &args[0], &[], &vec![])? {
                    Some(cd) => {
                        let (f, mut all) = self.with_table("set′");
                        all.push(cd);
                        Ok(app(f, all))
                    }
                    None => Err(Err::Print("a set about a free parameter that is not written with set-builders, enumerations and their operations has no value to print".to_string())),
                }
            }
            Term::App(f, args) if **f == var("setbᴰ") && args.len() == 6 => {
                // { x in C | φ }: the finite set of the solutions when φ is solved, else the set of the guard
                let guard = self.quote_replace(st, &args[3], loc)?;
                let plain = app("built_setᴰ", vec![args[1].clone(), args[2].clone(), guard.clone()]);
                let (x, phi, loc) = match (&args[4], &args[5]) {
                    (Term::Var(x), Term::Quote(phi, loc)) => (x, phi, loc),
                    _ => return Ok(plain),
                };
                if self.others(phi, x) {
                    return Ok(plain);
                }
                self.need(st, x);
                match self.q(st, phi, &[], loc, true) {
                    Err(_) => Ok(plain),
                    Ok(cd) => {
                        let k = self.code(st, x)?;
                        let solved = app("solved_gd", vec![var(ENV_NAME), k, cd]);
                        Ok(app("solved_setᴰ", vec![args[0].clone(), args[1].clone(), args[2].clone(), guard, solved]))
                    }
                }
            }
            Term::App(f, args) => {
                let f2 = self.quote_replace(st, f, loc)?;
                let view = matches!(&**f, Term::Var(n) if VIEWS.iter().any(|(v, _)| v == n));
                let mut as2 = vec![];
                for a in args {
                    as2.push(match a {
                        // a view of a statement reads the statement as it is written, not its normal form
                        Term::Quote(e, loc) if view => self.q(st, e, &[], loc, true)?,
                        _ if view && self.c.class_of(loc, a).map_or(false, |c| self.c.is_prop(&c)) => {
                            let s = self.quote_replace(st, a, loc)?;
                            app("code_rd", vec![s])
                        }
                        _ => self.quote_replace(st, a, loc)?,
                    });
                }
                Ok(Term::App(Box::new(f2), as2))
            }
            Term::Lam(ps, b) => {
                let mut inner = loc.clone();
                for (n, c) in ps {
                    loc_insert(&mut inner, n, c.clone().unwrap_or(Ty::F));
                }
                Ok(Term::Lam(ps.clone(), Box::new(self.quote_replace(st, b, &inner)?)))
            }
            Term::Var(n) => Ok(match VIEWS.iter().find(|(v, _)| v == n) {
                Some((_, view)) => {
                    let (f, args) = self.with_table(view);
                    app(f, args)
                }
                None => t.clone(),
            }),
            _ => Ok(t.clone()),
        }
    }

    /// does the statement φ contain a parameter other than x?
    fn others(&self, t: &Term, x: &str) -> bool {
        match t {
            Term::Var(n) => n != x && !is_binder(n) && self.c.needs_free(n),
            Term::App(f, args) => self.others(f, x) || args.iter().any(|a| self.others(a, x)),
            Term::Lam(_, b) | Term::Quote(b, _) => self.others(b, x),
            _ => false,
        }
    }

    /// the one table of definitions for the whole program
    pub fn quote_table(&self, st: &mut QS) -> R<Term> {
        let mut entries: Vec<(String, Term)> = vec![];
        let mut k = 0;
        while k < st.needed.len() {
            let name = st.needed[k].clone();
            let cd = self.code(st, &name)?;
            let dc = self.definition_code(st, &name)?;
            entries.push((name, app("⊗", vec![cd, dc])));
            k += 1;
        }
        let unk_names: Vec<&str> = self.free.iter().map(|(n, _)| n.as_str()).collect();
        let mut first: Vec<(usize, Term)> = entries
            .iter()
            .filter_map(|(n, e)| unk_names.iter().position(|u| *u == n.as_str()).map(|i| (i, e.clone())))
            .collect();
        // in declaration order, the names that set-builders bind before them: {x in D | x + y == 3} is written so
        first.sort_by_key(|(i, _)| (!is_binder(unk_names[*i]), *i)); // stable
        let rest = entries.iter().filter(|(n, _)| !unk_names.contains(&n.as_str())).map(|(_, e)| e.clone());
        let all: Vec<Term> = first.into_iter().map(|(_, e)| e).chain(rest).collect();
        let mut out = var("⊘");
        for e in all.into_iter().rev() {
            out = app("∷", vec![e, out]);
        }
        Ok(out)
    }
}

fn cons(xs: Vec<Term>) -> Term {
    xs.into_iter().rev().fold(var("⊘"), |l, x| app("∷", vec![x, l]))
}

/// the elements of a list that is written out: ∷ x (∷ y ⊘)
fn chain_of(t: &Term) -> Option<Vec<&Term>> {
    let (mut out, mut t) = (vec![], t);
    loop {
        match t {
            Term::Var(n) if n == "⊘" => return Some(out),
            Term::App(f, xs) if **f == var("∷") && xs.len() == 2 => {
                out.push(&xs[0]);
                t = &xs[1];
            }
            _ => return None,
        }
    }
}

fn mentions_class(c: &Ty, name: &str) -> bool {
    match c {
        Ty::K(n, a) => n == name || a.iter().any(|x| mentions_class(x, name)),
        _ => false,
    }
}

fn free_in(t: &Term, names: &HashSet<String>) -> bool {
    match t {
        Term::Var(n) => names.contains(n),
        Term::App(f, args) => free_in(f, names) || args.iter().any(|a| free_in(a, names)),
        Term::Lam(ps, b) => {
            let mut rest = names.clone();
            for (n, _) in ps {
                rest.remove(n);
            }
            free_in(b, &rest)
        }
        Term::Quote(e, _) => free_in(e, names),
        _ => false,
    }
}
