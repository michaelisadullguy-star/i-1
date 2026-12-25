//! classes.rs -- the class checker of i-1 (counterpart of pymo/classes.py).
//!
//! The language has no types.  A class is a SET OF MATHEMATICS together with a representation of its elements by codes: the fields ℂ, ℝ, ℚ(i), ℚ, the
//! rings ℤ[i] and ℤ, the naturals ℕ, and the sets that are built from them.  A declaration  x ∶ C  is the statement x ∈ C.  The checker proves the
//! memberships that follow from the declarations; a membership in a set that is given by a condition is checked at the value (docs/foundation.md).
//!
//! Rules (all enforced here)
//!   * every symbol must be DECLARED  (name ∶ class)  before it is defined or used;
//!   * classes are terms:  atoms (ℕ ℤ ℚ ℝ ℤ[i] ℚ[i] ℝ[i] 𝔹 𝕮 𝕊 𝔻 …)  and constructors  (→ A B) (𝔏 A) (𝔖 A) (𝔗 A) (𝔄 A) (𝔓 A B);
//!   * a symbol may carry several declarations (overloads = an intersection of classes);
//!   * facts   (⊆ A B)  subclass,   (≣ A B)  class equation,   (↪ f)  f is a canonical (widening) coercion;
//!   * lambda binders must be annotated   (x ∶ A ↦ …);   definition parameters take their classes from the declaration;
//!   * numerals get the smallest class containing their value:  ℕ ⊆ ℤ ⊆ ℤ[i] ⊆ ℚ[i],  ℤ ⊆ ℚ ⊆ ℚ[i],  radix numerals are ℚ or ℚ[i];
//!   * 'trusted' files (the prelude) have their signatures recorded but their bodies are NOT checked.
//!
//! Declarations of a program (docs/predicates.md §2; the rules are those of pymo/classes.py): every declaration has a definition;
//! x ≔ (sym "x")  makes x a FREE PARAMETER,  x ≔ (unknown "x")  a placeholder; an embedded declaration and an ascribed name
//! ((sym "x") in D) build the symbol σ(x, D), written x‹D›; the errors are  name mismatch  and  name occupied.
//!
//! Statements (the class Prop, spec Ω): STATEMENTS have class Ω and are marked  Quote φ (classes of the variables bound outside φ); quote.rs writes φ as a code and the simplifier computes its
//! simplest form when it is evaluated.
//!
//! A class error is a value (`Err(String)` of `Check`), not an exception: the program is checked statement by statement and every
//! error is collected.
use crate::base::*;
use crate::bigint::Int;
use crate::syntax::*;
use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::rc::Rc;

pub type Check<T> = Result<T, String>;

/// the covariant class constructors
const COV: [&str; 4] = ["𝔏", "𝔖", "𝔗", "𝔓"];

pub const REL_R: [&str; 6] = ["≐ᴿ", "≠ᴿ", "≺ᴿ", "⩽ᴿ", "≻ᴿ", "⩾ᴿ"];

/// connectives on statements -> the connective their code uses
pub const CONN_O: [(&str, &str); 5] = [("∧Ω", "∧"), ("∨Ω", "∨"), ("¬Ω", "¬"), ("⇒Ω", "⇒"), ("⇔Ω", "⇔")];

pub fn is_conn_o(n: &str) -> bool {
    CONN_O.iter().any(|(a, _)| *a == n)
}

/// definition sets (lib/sets.imo): a set term is a code, simplified as a statement is
pub const SETS: [&str; 11] = ["setb", "enum", "enumᴿ", "∈ᶜ", "∪ᶜ", "∩ᶜ", "∖ᶜ", "∁ᶜ", "≐ᶜ", "≠ᶜ", "⊆ᶜ"];
/// the operations on sets whose value is a statement
pub const SET_RELATIONS: [&str; 4] = ["∈ᶜ", "≐ᶜ", "≠ᶜ", "⊆ᶜ"];
/// the statement quantifiers over a domain (lib/decide.imo): they bind their symbol as setb does
pub const QUANTIFY: [&str; 2] = ["∀Ω", "∃Ω"];
pub const ENUM: [&str; 2] = ["enum", "enumᴿ"];

/// the class of characters: a subclass of ℕ whose values are written as characters
const CHAR: &str = "𝕮";
/// the classes whose values have no literal in a statement: functions, sets that are given by programs, sequences, statements, values without a class
const NO_LITERAL: [&str; 17] = ["→", "𝔖", "𝔗", "Cls", DSET, "Clsᶜ", "Rel", FREE, "Any", "Stream", "LList", "Theorem", "Ω", "𝔔", RECORD, "𝕽", "𝒩"];

fn set_of(d: Ty) -> Ty {
    Ty::K("Cls".to_string(), vec![d])
}

fn coercion_cost(name: &str) -> i32 {
    if ["decide", "decideⱽ", "truthⱽ"].contains(&name) {
        2
    } else {
        1
    }
}

/// the domains of free parameters: the first number class (in this order) that contains the declared class
const DOMAINS: [(&str, i64); 8] = [("𝔹", 7), ("ℕ", 6), ("ℤ", 5), ("ℚ", 3), ("ℤ[i]", 4), ("ℚ[i]", 2), ("ℝ", 1), ("ℝ[i]", 0)];

/// a symbol as it is written in a message: a human name without the mark of its notation (hum:prefix not -> not)
fn spoken(name: &str) -> &str {
    let name = name.strip_prefix("hum:").unwrap_or(name);
    name.strip_prefix("prefix ").unwrap_or(name)
}

pub fn prop_ty() -> Ty {
    kk("Ω")
}
pub fn bool_ty() -> Ty {
    kk("𝔹")
}
pub fn num_ty() -> Ty {
    kk("ℚ[i]")
}

const ARROW: &str = "→";
/// the class of the records of a class (lib/class.imo): a leading parameter of this class is filled in by the checker
const RECORD: &str = "𝔎";
/// the records the checker fills in: the representation of a class (lib/class.imo) and the operations of a ring or field on it (lib/struct.imo)
const RECORDS: [&str; 2] = [RECORD, "𝕽"];
/// the kind of a static parameter of a class: a closed numeral, the 5 of Zmod(5) (docs/spec Definition 14.10)
const STATIC: &str = "𝒩";
/// the class of the values whose class is forgotten
const FREE: &str = "𝟏";
/// the definition sets that are given by a guard, and the finite sets (lib/finset.imo)
const DSET: &str = "Dset";
/// a set over any other class that is written with a parameter: the code of its set term, as the sets over the number classes are
pub const CODED: &str = "Clsᶜ";
const FSET: &str = "Set";
/// the operations and the relations of two sets
const SET_WORDS: [&str; 7] = ["union", "inter", "setminus", "==", "/=", "<=", "<"];
const MAP: &str = "Map";
const HF: &str = "HF";
/// the quantifiers whose binder takes its class from the set it ranges over
const QUANT: [&str; 11] = ["hum:forall", "hum:exists", "∀ₗ", "∃ₗ", "∀ⱽ", "∃ⱽ", "∀ₛ", "∃ₛ", "∀ᵦ", "∃ᵦ", "∀ₘ"];

// ---------------------------------------------------------------- the checker
#[derive(Clone)]
pub struct Checker {
    /// human class name -> class
    pub class_names: HashMap<String, String>,
    /// the program is a state of a trace, whose definitions are terms of the core calculus without classes
    pub unchecked: bool,
    /// the axiomatic system that the program installs, and whether it is a formal one (lib/system.imo)
    pub system: Option<(String, bool)>,
    /// name -> arity
    pub classes: HashMap<String, usize>,
    /// which arguments of a class constructor are static parameters
    statics: HashMap<String, Vec<bool>>,
    /// the class that the term under the checker is declared to have (it fixes the class of a result like zmod(7))
    want: RefCell<Option<Ty>>,
    /// symbols whose declared result is 𝒮
    pub formers: HashSet<String>,
    /// value symbol -> classes
    pub sigs: HashMap<String, Vec<Ty>>,
    /// (sub, super)
    pub facts: Vec<(Ty, Ty)>,
    /// normalised sub -> its supers, in order
    pub fact_idx: HashMap<Ty, Vec<Ty>>,
    /// atom -> class
    pub eqs: HashMap<String, Ty>,
    pub coercions: Vec<String>,
    /// the covariant class constructors: the built-in ones and those declared with (↗ C)
    pub cov: HashSet<String>,
    pub defined: HashSet<String>,
    /// human symbol -> spec symbols
    pub overloads: BTreeMap<String, Vec<String>>,
    /// free parameter -> its domain code (0 ℂ … 6 ℕ), in declaration order
    pub free: Vec<(String, Option<i64>)>,
    /// name the program defines -> (its declared class, the number of its definitions)
    pub program: HashMap<String, (Ty, usize)>,
    /// names the program declares and nothing defines: an error
    pub undefined: HashSet<String>,
    /// the symbols x‹D› built while the current statement is checked
    pub embedded: Vec<(String, Ty)>,
    /// the declarations with a set in the place of a class, as they are written
    labelled: HashMap<String, Ty>,
    /// a free parameter -> the label and the set of its domain (docs/spec Definition 13.2)
    pub guards: HashMap<String, (String, Term)>,
    /// a function in a statement, h or h‹C› -> the classes of its arguments (quote.rs), for the printer
    pub taken: HashMap<String, Vec<Option<Ty>>>,
    /// the functions of the program that are not recursive and whose bodies contain a statement
    states: HashSet<String>,
    /// the names whose declaration has an error
    refused: HashSet<String>,
    /// the specifications of occupied names: the message of a refuted one, and the statement that the narrower domain is inside the declared one
    pub duties: Vec<(String, Term)>,
    specified: bool,
    /// the classes of the variables around the term that is being elaborated
    locals: Loc,
    /// spec symbol -> its human name (reverse doc 2), set by the program
    pub human: HashMap<String, String>,
    /// program symbols whose definitions mention a free parameter (estimated before checking)
    pub raw_taint: HashSet<String>,
    /// program symbol -> does its checked body need the value of a free parameter?
    pub taint: HashMap<String, bool>,
    /// the registered class records, (⊩ r) with r ∶ 𝔎 C or r ∶ 𝔎 α → … → 𝔎 (C α …)   (lib/class.imo)
    pub instances: Vec<String>,
    /// the records that the definition being checked takes as parameters: class -> the name of the parameter
    records: RefCell<Vec<(Ty, String)>>,
    /// the names bound in the definition that is being checked
    binders: RefCell<HashSet<String>>,
    /// why the last application was refused, when the reason is a class without a record
    why: RefCell<Option<String>>,
    /// is a finite set or a mapping taken for the element of a larger class?
    widen: Cell<bool>,
    /// what is known about the subterms of the definition being checked
    memo: RefCell<Option<Memo>>,
    /// the binder symbols x‹∈D› that the definition being checked needs and that are not registered yet
    pending: RefCell<Vec<(String, Ty)>>,
}

/// The class and the checked form of a subterm, for the class that is wanted of it.  An application whose arguments do not determine their
/// classes asks for them again with the class it expects; without a memo the work would double with every level of nesting.
/// A subterm is known by its address: the raw terms stay in place while a definition is checked, those built on the way are in `built`.
#[derive(Clone, Default)]
struct Memo {
    known: HashMap<*const Term, Vec<(Option<Ty>, Check<(Ty, Term)>)>>,
    built: Vec<Rc<Term>>,
    /// the number of nodes stored
    size: usize,
}

/// the results stored are at most this many nodes (then all are forgotten: they are computed again when they are needed) …
const MEMO_NODES: usize = 2_000_000;
/// … and a result that nothing was expected of is stored when it has at most this many
const MEMO_SMALL: usize = 2_000;

/// the number of nodes of a term, counted up to a limit
fn nodes(t: &Term, limit: usize) -> usize {
    let mut n = 0;
    let mut todo = vec![t];
    while let Some(t) = todo.pop() {
        n += 1;
        if n > limit {
            break;
        }
        match t {
            Term::App(f, xs) => {
                todo.push(f);
                todo.extend(xs);
            }
            Term::Lam(_, b) | Term::Asc(b, _) | Term::Embed(_, b) | Term::Quote(b, _) => todo.push(b),
            _ => {}
        }
    }
    n
}

/// are the candidates all declarations with implicit records?
fn best_general(k: &Checker, ents: &[(String, Ty)], cands: &[&(String, Ty, (Ty, Vec<Term>, i32))]) -> bool {
    cands.len() > 1 && cands.iter().all(|c| ents.iter().any(|(n, e)| *n == c.0 && !k.implicit(e).0.is_empty()))
}

/// why  x in C |-> e  among these terms is no function: x has a value in its scope, so it is a maplet (docs/spec Definition 16.3)
fn entry_hint(ts: &[&Term]) -> String {
    for t in ts {
        if let Term::App(f, xs) = t {
            if let (true, Some(Term::Asc(k, _))) = (**f == var("hum:maplet"), xs.first()) {
                if let Term::Var(n) = &**k {
                    return format!(";  {} has a value here, so  {} in … |-> …  is an entry of a mapping with the key {}, not a function: give the binder another name", n, n, n);
                }
            }
        }
    }
    String::new()
}

/// what is left of a chain of arrows after n arguments
fn result_after(t: &Ty, n: usize) -> Option<Ty> {
    let (ps, r) = chain(t);
    if n > ps.len() {
        return None;
    }
    Some(mk_chain(&ps[n..], r))
}

/// does the class of no value (the elements of []) occur in a class?
fn has_empty(c: &Ty) -> bool {
    match c {
        Ty::F => true,
        Ty::K(_, a) => a.iter().any(has_empty),
        _ => false,
    }
}

/// has every class variable of a pattern got its value?  (the values may be class variables of the definition that is checked)
fn bound_vars(c: &Ty, s: &Subst) -> bool {
    match c {
        Ty::V(n) => s.get(n).is_some(),
        Ty::K(_, a) => a.iter().all(|x| bound_vars(x, s)),
        _ => true,
    }
}

fn is_record_class(c: &Ty) -> bool {
    matches!(c, Ty::K(k, a) if RECORDS.contains(&k.as_str()) && a.len() == 1)
}

/// is a part of the class c not known (the elements of an empty set)?
fn is_open(c: &Ty) -> bool {
    match c {
        Ty::K(_, a) => a.iter().any(is_open),
        Ty::F => true,
        Ty::V(_) => false,
    }
}

fn class_size(c: &Ty) -> i64 {
    1 + if let Ty::K(_, a) = c { a.iter().map(class_size).sum() } else { 0 }
}

impl Checker {
    pub fn new() -> Checker {
        let mut classes = HashMap::new();
        classes.insert("→".to_string(), 2);
        classes.insert("𝒦".to_string(), 0);
        classes.insert("𝒮".to_string(), 0);
        classes.insert(CODED.to_string(), 1);
        Checker {
            classes,
            statics: HashMap::new(),
            want: RefCell::new(None),
            formers: HashSet::new(),
            sigs: HashMap::new(),
            facts: vec![],
            fact_idx: HashMap::new(),
            eqs: HashMap::new(),
            system: None,
            unchecked: false,
            class_names: HashMap::new(),
            coercions: vec![],
            cov: COV.iter().map(|s| s.to_string()).collect(),
            defined: HashSet::new(),
            overloads: BTreeMap::new(),
            free: vec![],
            program: HashMap::new(),
            undefined: HashSet::new(),
            embedded: vec![],
            labelled: HashMap::new(),
            guards: HashMap::new(),
            taken: HashMap::new(),
            states: HashSet::new(),
            refused: HashSet::new(),
            duties: vec![],
            specified: false,
            locals: vec![],
            human: HashMap::new(),
            raw_taint: HashSet::new(),
            taint: HashMap::new(),
            instances: vec![],
            records: RefCell::new(vec![]),
            binders: RefCell::new(HashSet::new()),
            why: RefCell::new(None),
            widen: Cell::new(false),
            memo: RefCell::new(None),
            pending: RefCell::new(vec![]),
        }
    }

    // ------------------------------------------------------------ class records
    /// The leading parameters of class 𝔎 C in a declaration are filled in by the checker: a function f ∶ 𝔎 α → α → … is applied to values
    /// only, and gets the record of their class (recognizer, encoder, decoder, equality, printer) in front of them.
    pub fn implicit<'a>(&self, t: &'a Ty) -> (Vec<&'a Ty>, &'a Ty) {
        let mut cs = vec![];
        let mut cur = t;
        while let Ty::K(n, a) = cur {
            match (n.as_str(), a.as_slice()) {
                (ARROW, [Ty::K(k, c), r]) if RECORDS.contains(&k.as_str()) && c.len() == 1 => {
                    if let Ty::K(_, ps) = cur {
                        cs.push(&ps[0]);
                    }
                    cur = r;
                }
                _ => break,
            }
        }
        (cs, cur)
    }

    /// is c a class of texts (the values are words over the code points)?
    pub fn is_text(&self, c: &Ty) -> bool {
        let c = self.norm(c);
        let char_ = self.norm(&kk("𝕮"));
        c == char_ || matches!(&c, Ty::K(k, a) if k == "𝔏" && a.len() == 1 && self.norm(&a[0]) == char_)
    }

    /// the record of the class c, built from the registered ones; an error names the class that has none
    pub fn record(&self, c: &Ty) -> Check<Term> {
        self.instance(&Ty::K(RECORD.to_string(), vec![c.clone()]))
    }

    /// the value of a class of records, 𝔎 c or ℜ c, that the registered ones give
    fn instance(&self, want: &Ty) -> Check<Term> {
        let want = self.norm(want);
        let (kind, c) = match &want {
            Ty::K(k, a) if a.len() == 1 => (k.as_str(), &a[0]),
            _ => return Err(format!("{} is not a class of records", show_type(&want))),
        };
        if kind == RECORD {
            match c {
                Ty::F => return Ok(var("∅ᴷ")), // the class of no value (the elements of an empty list): any record serves
                Ty::K(n, a) if a.is_empty() && is_static(n) => return Ok(app("stᴷ", vec![Term::Num(n.clone())])),
                _ => {}
            }
        }
        if let Some((_, n)) = self.records.borrow().iter().find(|(d, _)| *d == want) {
            return Ok(var(n));
        }
        let mut inner = None;
        for r in &self.instances {
            for e in self.sigs.get(r).map(|v| v.as_slice()).unwrap_or(&[]) {
                let (ps, res) = chain(e);
                let pat = match &res {
                    Ty::K(k, a) if k == kind && a.len() == 1 => &a[0],
                    _ => continue,
                };
                if let Some(s) = self.do_match(pat, c, &Subst::new(), Mode::Eq) {
                    let args: Check<Vec<Term>> = ps
                        .iter()
                        .map(|p| match p {
                            Ty::K(k, a) if RECORDS.contains(&k.as_str()) && a.len() == 1 => self.instance(&subst(p, &s, true)),
                            _ => Err(format!("the record {} takes a parameter of class {}", r, show_type(p))),
                        })
                        .collect();
                    match args {
                        Ok(a) if a.is_empty() => return Ok(var(r)),
                        Ok(a) => return Ok(Term::App(Box::new(var(r)), a)),
                        Err(e) => inner = Some(e),
                    }
                }
            }
        }
        Err(inner.unwrap_or_else(|| {
            if kind == RECORD {
                format!("the class {} has no representation: its values have no code", show_type(c))
            } else {
                format!("no ring or field operations are registered for the class {}", show_type(c))
            }
        }))
    }

    // ------------------------------------------------------------ class terms
    pub fn term_to_type(t: &Term) -> Check<Ty> {
        match t {
            Term::Var(n) => Ok(if is_class_var(n) { Ty::V(n.clone()) } else { kk(n) }),
            Term::Num(n) if is_static(n) => Ok(kk(n)),
            Term::App(f, args) => match &**f {
                Term::Var(n) => Ok(Ty::K(n.clone(), args.iter().map(Checker::term_to_type).collect::<Check<Vec<_>>>()?)),
                _ => Err(format!("not a class expression: {}", repr_term(t))),
            },
            _ => Err(format!("not a class expression: {}", repr_term(t))),
        }
    }

    // ------------------------------------------------------------ classes
    pub fn norm(&self, t: &Ty) -> Ty {
        match t {
            Ty::K(n, a) if a.is_empty() => match self.eqs.get(n) {
                Some(e) => self.norm(e),
                None => t.clone(),
            },
            Ty::K(n, a) => {
                let a: Vec<Ty> = a.iter().map(|x| self.norm(x)).collect();
                // a definition set over a number class is a statement about its elements (lib/sets.imo), over any other class a guard
                let guard = n == "Cls" && matches!(a.first(), Some(Ty::K(..))) && !self.classes.is_empty() && self.domain(&a[0]).is_none();
                Ty::K(if guard { DSET.to_string() } else { n.clone() }, a)
            }
            _ => t.clone(),
        }
    }

    pub fn wf(&self, t: &Ty) -> Check<()> {
        match t {
            Ty::V(_) | Ty::F => Ok(()),
            Ty::K(name, args) => match self.classes.get(name) {
                None => Err(format!("undeclared class {}", name)),
                Some(&k) => {
                    if k != args.len() {
                        Err(format!("class {} takes {} argument(s), got {}", name, k, args.len()))
                    } else {
                        let fixed = self.statics.get(name);
                        args.iter().enumerate().try_for_each(|(i, a)| match (a, fixed.map_or(false, |f| f[i])) {
                            (Ty::K(n, xs), true) if xs.is_empty() && is_static(n) => Ok(()),
                            (Ty::V(_), true) => Ok(()),
                            (_, true) => Err(format!("the argument {} of {} is a static parameter, a number that is written out, not the class {}", i + 1, name, show_type(a))),
                            (_, false) => self.wf(a),
                        })
                    }
                }
            },
        }
    }

    pub fn leq(&self, a: &Ty, b: &Ty) -> bool {
        let mut seen: Vec<(Ty, Ty)> = vec![];
        self.leq_s(&mut seen, a, b)
    }

    fn leq_s(&self, seen: &mut Vec<(Ty, Ty)>, a0: &Ty, b0: &Ty) -> bool {
        let a = self.norm(a0);
        let b = self.norm(b0);
        if a == b || a == Ty::F {
            return true;
        }
        if let (Ty::K(n, xs), Ty::K(m, ys)) = (&a, &b) {
            if n == m && !xs.is_empty() && xs.len() == ys.len() {
                let s = if n == ARROW {
                    self.leq_s(seen, &ys[0], &xs[0]) && self.leq_s(seen, &xs[1], &ys[1])
                } else if self.cov.contains(n) {
                    xs.iter().zip(ys.iter()).all(|(x, y)| self.leq_s(seen, x, y))
                } else {
                    flex_eq(&a, &b)
                };
                if s {
                    return true;
                }
            }
        }
        if let Some(supers) = self.fact_idx.get(&a) {
            for y in supers {
                let key = (a.clone(), y.clone());
                if seen.contains(&key) {
                    continue;
                }
                seen.push(key);
                let r = self.leq_s(seen, y, &b);
                seen.pop();
                if r {
                    return true;
                }
            }
        }
        false
    }

    /// a and every class that contains it, by the declared subclass facts
    fn ups(&self, a: &Ty) -> Vec<Ty> {
        let mut todo: Vec<Ty> = vec![self.norm(a)];
        let mut out: Vec<Ty> = vec![];
        while let Some(x) = todo.pop() {
            if out.contains(&x) {
                continue;
            }
            if let Some(supers) = self.fact_idx.get(&x) {
                for y in supers {
                    todo.push(self.norm(y));
                }
            }
            out.push(x);
        }
        out
    }

    /// the least class containing both a and b (e.g. ℤ[i] and ℚ give ℚ[i]); None if there is none or it is not unique
    pub fn join(&self, a0: &Ty, b0: &Ty) -> Option<Ty> {
        let a = self.norm(a0);
        let b = self.norm(b0);
        if let (Ty::K(n, xs), Ty::K(m, ys)) = (&a, &b) {
            if n == m && self.cov.contains(n) && !xs.is_empty() && xs.len() == ys.len() {
                let mut js = vec![];
                for (x, y) in xs.iter().zip(ys.iter()) {
                    let j = if self.leq(y, x) {
                        Some(x.clone())
                    } else if self.leq(x, y) {
                        Some(y.clone())
                    } else {
                        self.join(x, y)
                    };
                    match j {
                        Some(j) => js.push(j),
                        None => return None,
                    }
                }
                return Some(Ty::K(n.clone(), js));
            }
        }
        let ub = self.ups(&b);
        let common: Vec<Ty> = self.ups(&a).into_iter().filter(|x| ub.contains(x)).collect();
        let least: Vec<&Ty> = common.iter().filter(|x| !common.iter().any(|d| d != *x && self.leq(d, x))).collect();
        if least.len() == 1 {
            Some(least[0].clone())
        } else {
            None
        }
    }

    // ------------------------------------------------------------ matching a pattern against an actual class
    fn do_match(&self, p0: &Ty, a0: &Ty, s: &Subst, mode: Mode) -> Option<Subst> {
        let p = self.norm(p0);
        let a = self.norm(a0);
        match &p {
            Ty::V(pn) => match s.get(pn) {
                Some(b) => {
                    if a == Ty::F {
                        Some(s.clone())
                    } else if *b == Ty::F {
                        Some(s.insert(pn, a.clone()))
                    } else if mode == Mode::Eq {
                        if flex_eq(b, &a) {
                            Some(s.clone())
                        } else {
                            None
                        }
                    } else if self.leq(&a, b) {
                        Some(s.clone())
                    } else if self.leq(b, &a) {
                        Some(if mode == Mode::Pos { s.insert(pn, a.clone()) } else { s.clone() })
                    } else if mode == Mode::Pos {
                        self.join(&a, b).map(|j| s.insert(pn, j))
                    } else {
                        None
                    }
                }
                None => Some(s.insert(pn, a.clone())),
            },
            _ => {
                if !has_var(&p) {
                    if a == Ty::F {
                        return Some(s.clone());
                    }
                    let ok = match mode {
                        Mode::Pos => self.leq(&a, &p),
                        Mode::Neg => self.leq(&p, &a),
                        Mode::Eq => flex_eq(&p, &a),
                    };
                    return if ok { Some(s.clone()) } else { None };
                }
                if a == Ty::F {
                    return Some(s.clone());
                }
                let structural = match (&p, &a) {
                    (Ty::K(pn, pas), Ty::K(an, aas)) if pn == an && pas.len() == aas.len() => {
                        let mut cur = Some(s.clone());
                        for (i, (pp, aa)) in pas.iter().zip(aas.iter()).enumerate() {
                            let m = if pn == ARROW {
                                if i == 0 {
                                    mode.flip()
                                } else {
                                    mode
                                }
                            } else if self.cov.contains(pn) {
                                mode
                            } else {
                                Mode::Eq
                            };
                            cur = cur.and_then(|c| self.do_match(pp, aa, &c, m));
                            if cur.is_none() {
                                break;
                            }
                        }
                        cur
                    }
                    _ => None,
                };
                if structural.is_some() {
                    return structural;
                }
                if mode == Mode::Pos {
                    if let Some(supers) = self.fact_idx.get(&a) {
                        for y in supers {
                            if let Some(r) = self.do_match(&p, y, s, mode) {
                                return Some(r);
                            }
                        }
                    }
                }
                None
            }
        }
    }

    /// the domain code of a free parameter of class t: the first number class, in the order ℕ ℤ ℚ ℤ[i] ℚ[i] ℝ ℝ[i], that contains t
    pub fn domain(&self, t0: &Ty) -> Option<i64> {
        let t = self.norm(t0);
        match &t {
            Ty::K(n, _) if !has_var(&t) && n != CHAR => DOMAINS.iter().find(|(name, _)| self.classes.contains_key(*name) && self.leq(&t, &kk(name))).map(|(_, k)| *k),
            _ => None,
        }
    }

    /// the domain of a symbol: that of its number class, 7 for a statement too, 8 for every other class without variables (docs/spec Definition 13.2)
    pub fn symbol_domain(&self, t0: &Ty) -> Option<i64> {
        let t = self.norm(t0);
        match &t {
            _ if has_var(&t) => None,
            Ty::K(..) => self.domain(&t).or(Some(if t == prop_ty() { 7 } else { 8 })),
            _ => None,
        }
    }

    /// a class other than the number classes whose values are written as literals in a statement: a class with a record, built from such classes
    pub fn datum(&self, t0: &Ty) -> bool {
        match self.norm(t0) {
            Ty::K(n, a) => {
                !NO_LITERAL.contains(&n.as_str())
                    && self.domain(&kk(&n)).is_none()
                    && a.iter().all(|x| matches!(x, Ty::K(m, b) if b.is_empty() && is_static(m)) || self.domain(x).map_or(false, |k| k > 1) || self.datum(x))
                    && self.record(&Ty::K(n, a)).is_ok()
            }
            _ => false,
        }
    }

    // ------------------------------------------------------------ free parameters
    /// is c a class whose definition sets are guards: a class without variables that is not a number class?
    /// is it a quantifier over a whole number class, or over 𝔹, without a budget?
    fn over_domain(&self, f: &Term, args: &[Term]) -> bool {
        (*f == var("hum:forall") || *f == var("hum:exists"))
            && args.len() == 2
            && matches!(&args[1], Term::Asc(e, _) if **e == var("everyᴷ"))
            && matches!(&args[0], Term::Lam(ps, _) if ps.len() == 1 && ps[0].1.as_ref().map_or(false, |d| self.domain(d).is_some() || self.datum(d)))
    }

    // ------------------------------------------------------------ sets in the place of classes
    /// the class c with the class of the elements for every set in it
    fn settle(&mut self, c: &Ty, env: &HashMap<String, Option<String>>) -> Check<Ty> {
        Ok(match c {
            Ty::K(..) if label_set(c).is_some() => self.set_of_label(c, env)?.0,
            Ty::K(n, a) => Ty::K(n.clone(), a.iter().map(|x| self.settle(x, env)).collect::<Check<Vec<_>>>()?),
            _ => c.clone(),
        })
    }

    /// the class of the elements of the set of a label, and the checked set
    fn set_of_label(&mut self, c: &Ty, env: &HashMap<String, Option<String>>) -> Check<(Ty, Term)> {
        let text = label_text(c);
        let raw = label_set(c).unwrap();
        if let Term::Var(n) = &raw {
            if !env.contains_key(n) && loc_lookup(&self.locals, n).is_none() && !self.sigs.contains_key(n) {
                return Err(format!("{} is neither a class nor a set that is declared", text));
            }
        }
        let set = Rc::new(self.elaborate(&raw, env)?);
        if let Some(m) = self.memo.borrow_mut().as_mut() {
            m.built.push(set.clone());
        }
        let (k, checked) = loop {
            let r = self.synth(&self.locals.clone(), &set);
            let wanted = std::mem::take(&mut *self.pending.borrow_mut());
            if wanted.is_empty() {
                break r?;
            }
            for (x, d) in wanted {
                self.symbol(&x, &d, true)?;
            }
        };
        match self.member_class(&k) {
            Some(d) if !matches!(self.norm(&k), Ty::K(n, _) if n == "𝔏") => Ok((d, checked)),
            _ => Err(format!("{} stands in the place of a class and is not a set, but of class {}", text, show_type(&k))),
        }
    }

    /// the definition of a function or a value that is declared with sets in the place of classes: its value is said to be in its set, and its
    /// arguments are checked (docs/spec Definitions 7.3 and 9.4)
    fn with_labels(&self, c: &Ty, params: &[String], body: &Term) -> Check<(Vec<String>, Term)> {
        let (ps, r) = chain(c);
        let last = ps.iter().rposition(|p| label_set(p).is_some()).map_or(0, |i| i + 1);
        let arity = if label_set(&r).is_some() { ps.len() } else { last };
        let (mut names, mut body) = (params.to_vec(), body.clone());
        while names.len() < arity {
            body = match body {
                Term::Lam(mut bs, b) if bs[0].1.is_none() => {
                    names.push(bs.remove(0).0);
                    if bs.is_empty() { *b } else { Term::Lam(bs, b) }
                }
                f => {
                    let mut x = "x".to_string();
                    while names.contains(&x) || has_name(&f, &x) {
                        x.push('′');
                    }
                    names.push(x.clone());
                    match f {
                        Term::App(g, mut a) if !matches!(&*g, Term::Var(n) if n == "hum:label" || n == "hum:guarded") => {
                            a.push(var(&x));
                            Term::App(g, a)
                        }
                        f => Term::App(Box::new(f), vec![var(&x)]),
                    }
                }
            };
        }
        let clash = |s: &Term| names.iter().find(|n| has_name(s, n)).map_or(Ok(()), |n| Err(format!("{} is a parameter here, and the set of a declaration uses that name", n)));
        if let Some(s) = label_set(&r) {
            clash(&s)?;
            body = app("hum:label", vec![Term::Str(label_text(&r)), s, body]);
        }
        for i in (0..last).rev() {
            if let Some(s) = label_set(&ps[i]) {
                clash(&s)?;
                body = app("hum:guarded", vec![Term::Str(label_text(&ps[i])), s, var(&names[i]), body]);
            }
        }
        Ok((names, body))
    }

    fn guarded(&self, c: &Ty) -> bool {
        matches!(self.norm(c), Ty::K(..)) && self.domain(c).is_none()
    }

    fn check_symbol(&self, t: &Ty) -> Check<i64> {
        self.symbol_domain(t).ok_or_else(|| format!("a free parameter ranges over a class without variables, not over {}", show_type(t)))
    }

    fn check_domain(&self, t: &Ty, what: &str) -> Check<i64> {
        self.domain(t).ok_or_else(|| {
            format!(
                "{} a number class (a class below ℕ ℤ ℚ ℤ[i] ℚ[i] ℝ ℝ[i] — human \\NN \\ZZ \\QQ \\Z \\Q \\RR \\CC), not over {}",
                what,
                show_type(t)
            )
        })
    }

    /// the program installs a system.  Under a formal one the views of a statement have relative classes, and a statement has no verdict
    pub fn install(&mut self, name: &str, formal: bool) {
        self.system = Some((name.to_string(), formal));
        if formal {
            for view in ["alternatives", "verdict_pair", "verdict_pair_at"] {
                if let Some(entries) = self.sigs.get_mut(view) {
                    for t in entries.iter_mut() {
                        let (ps, r) = chain(t);
                        *t = mk_chain(&ps, Ty::K("Rel".to_string(), vec![r]));
                    }
                }
            }
            self.coercions.retain(|c| c != "truthⱽ");
        }
    }

    pub fn is_free(&self, name: &str) -> bool {
        self.free.iter().any(|(n, _)| n == name)
    }

    /// the human name of a spec symbol (reverse doc 2; a symbol of the program is its own name, and x‹D› is x)
    pub fn hum_name<'a>(&'a self, spec: &'a str) -> &'a str {
        self.human.get(spec).map_or_else(|| base_name(spec), |h| h.as_str())
    }

    /// is the string `literal` the name of the declared symbol `name`?  (its spec or its human name; x for x‹D›)
    fn names(&self, name: &str, literal: &str) -> bool {
        literal == name || literal == self.hum_name(name) || literal == base_name(name)
    }

    fn mismatch(&self, name: &str, f: &str) -> String {
        format!("name mismatch: {} takes the literal of the name that is declared:  {} \"{}\"", f, f, self.hum_name(base_name(name)))
    }

    /// is there a registered embedding of the class a in the class b — a chain of subclass facts, or one canonical coercion that loses
    /// nothing (ℚ → ℝ) between two such chains?
    fn embeds(&self, a: &Ty, b: &Ty) -> bool {
        self.leq(a, b)
            || self.coercions.iter().filter(|c| coercion_cost(c) == 1).any(|c| {
                self.sigs.get(c).map_or(false, |es| {
                    es.iter().any(|e| {
                        let (ps, r) = chain(e);
                        ps.len() == 1 && self.leq(a, &ps[0]) && self.leq(&r, b)
                    })
                })
            })
    }

    /// the symbol σ(name, d) of an embedded declaration or an ascribed name: its spec name (x, or x‹D›); for the name that a
    /// set-builder binds (binder) x‹∈D›, which is never a free parameter
    fn symbol(&mut self, name: &str, d: &Ty, binder: bool) -> Check<String> {
        self.symbol_in(name, d, binder, None)
    }

    /// the symbol σ(x, D), or σ(x, S) with the label of the set S of elements of D
    fn symbol_in(&mut self, name: &str, d: &Ty, binder: bool, guard: Option<(String, Term)>) -> Check<String> {
        self.wf(d)?;
        let k = self.check_symbol(d)?;
        let same = |c: &Ty| self.same(c, d);
        if let Some((c, _)) = self.program.get(name) {
            if self.is_free(name) && same(c) && !binder && self.guards.get(name).map(|g| &g.0) == guard.as_ref().map(|g| &g.0) {
                return Ok(name.to_string()); // the registered parameter itself
            }
            if !self.embeds(d, c) {
                let what = if self.is_free(name) { "a free parameter" } else { "defined" };
                return Err(format!("name occupied: {} is {} in {}, which does not contain {}", name, what, show_type(c), show_type(d)));
            }
        }
        // one symbol for each name and class
        let mut n = if binder { binder_name(name, d) } else { format!("{}‹{}›", name, show_type(d)) };
        match &guard {
            None => {
                if let Some(n) = self.known_symbol(name, d, binder) {
                    return Ok(n);
                }
            }
            Some((l, _)) => {
                if let Some(s) = self.free.iter().map(|(m, _)| m).find(|m| base_name(m) == name && !self.program.contains_key(*m) && self.guards.get(*m).map_or(false, |g| g.0 == *l)) {
                    return Ok(s.clone());
                }
                let k = self.free.iter().filter(|(m, _)| m.starts_with(&format!("{}‹", name))).count() + 1;
                n = format!("{}‹{}∣{}›", name, show_type(d), "′".repeat(k));
            }
        }
        if let Some(g) = guard {
            self.guards.insert(n.clone(), g);
        }
        self.free.push((n.clone(), Some(k)));
        self.sigs.insert(n.clone(), vec![d.clone()]);
        self.embedded.push((n.clone(), d.clone()));
        Ok(n)
    }

    /// the name x‹D› or x‹∈D› of a symbol with its domain, which the output of a program mentions, is its declaration
    fn named_symbol(&mut self, n: &str) -> Check<()> {
        if self.sigs.contains_key(n) || self.refused.contains(n) || !n.ends_with('›') || n.contains('∣') {
            return Ok(());
        }
        if let Some((x, d)) = n[..n.len() - '›'.len_utf8()].split_once('‹') {
            let of = d.strip_prefix('∈').unwrap_or(d);
            if let Ok(c) = parse_class(&of.chars().map(ascii_digit).collect::<String>()) {
                self.symbol(x, &c, d.starts_with('∈'))?;
            }
        }
        Ok(())
    }

    fn same(&self, c: &Ty, d: &Ty) -> bool {
        self.leq(c, d) && self.leq(d, c)
    }

    /// the symbol of this name and class that is built already
    fn known_symbol(&self, name: &str, d: &Ty, binder: bool) -> Option<String> {
        let is = |n: &str| !self.program.contains_key(n) && base_name(n) == name && is_binder(n) == binder;
        self.free.iter().map(|(n, _)| n).find(|n| is(n) && !self.guards.contains_key(*n) && self.sigs.get(*n).and_then(|v| v.first()).map_or(false, |c| self.same(c, d))).cloned()
    }

    /// (forall x in S . φ) or (exists …) over a set S of numbers, as the statement that the quantifier over the class of its elements makes:
    /// ∀x. x ∈ S ⇒ φ, ∃x. x ∈ S ∧ φ.  The symbol x is registered when the definition has been read (`pending`), and it is read again
    fn over_set(&self, loc: &Loc, universal: bool, x: &str, d: &Ty, set: &Term, body: &Term) -> Check<(Ty, Term)> {
        let s = match self.known_symbol(x, d, true) {
            Some(s) => s,
            None => {
                self.pending.borrow_mut().push((x.to_string(), d.clone()));
                return Err(format!("the symbol {} is not registered", x));
            }
        };
        let member = app("hum:member", vec![var(&s), set.clone()]);
        let holds = renamed(body, x, &s);
        let t = Rc::new(app(if universal { "∀Ω" } else { "∃Ω" }, vec![var(&s), app(if universal { "⇒Ω" } else { "∧Ω" }, vec![member, holds])]));
        if let Some(m) = self.memo.borrow_mut().as_mut() {
            m.built.push(t.clone());
        }
        self.synth(loc, &t)
    }

    /// does the value of the (checked) term t depend on a symbol — a free parameter, or a name that a quantifier or a set-builder around t binds?
    /// (docs/spec Definition 13.3: such a term is a statement, not a verdict.)  A variable whose value is a statement or a set may contain one
    pub fn symbolic(&self, loc: &Loc, t: &Term, bound: &[String]) -> bool {
        match t {
            Term::Var(n) => match loc_lookup(loc, n) {
                Some(c) => self.is_prop(c) || self.set_elem(c).is_some(),
                None => !bound.contains(n) && (self.is_free(n) || self.raw_taint.contains(n)),
            },
            Term::App(f, args) if **f == var("setbᴰ") && args.len() == 6 => args[..4].iter().any(|a| self.symbolic(loc, a, bound)),
            Term::App(f, args) => {
                if let (Term::Var(h), [Term::Var(x), b]) = (&**f, args.as_slice()) {
                    if h == "setb" || QUANTIFY.contains(&h.as_str()) {
                        return self.symbolic(loc, b, &[bound, &[x.clone()]].concat());
                    }
                }
                self.symbolic(loc, f, bound) || args.iter().any(|a| self.symbolic(loc, a, bound))
            }
            Term::Lam(ps, b) => self.symbolic(loc, b, &[bound, &ps.iter().map(|p| p.0.clone()).collect::<Vec<_>>()].concat()),
            Term::Quote(b, _) => self.symbolic(loc, b, bound),
            _ => false,
        }
    }

    /// does the (checked) statement t contain a symbol or a quantifier?
    pub fn is_open(&self, t: &Term) -> bool {
        fn quantified(t: &Term) -> bool {
            match t {
                Term::Var(n) => QUANTIFY.contains(&n.as_str()),
                Term::App(f, args) => quantified(f) || args.iter().any(quantified),
                Term::Lam(_, b) | Term::Quote(b, _) => quantified(b),
                _ => false,
            }
        }
        self.symbolic(&vec![], t, &[]) || quantified(t)
    }

    /// the raw term t with its symbols built, before any class is inferred: an ascribed name ((sym "x") in D) becomes the symbol
    /// σ(x, D), and the names of an embedded declaration are replaced by their symbols in its statement — Embed([], φ) remains, so that
    /// synth can check that φ is one.  env: name -> the symbol it stands for, or None where a λ or a parameter binds it
    /// the nominal comparison of two classes (docs/spec Definition 12.3): the same class expression, decided when the program is checked
    fn compared(&self, f: &Term, args: &[Term]) -> Option<bool> {
        let same = match f {
            Term::Var(n) if n == "hum:!=" || n == "hum:==" => true,
            Term::Var(n) if n == "hum:/!=" || n == "hum:/=" => false,
            _ => return None,
        };
        let (a, b) = (self.class_term(&args[0])?, self.class_term(&args[1])?);
        Some((self.norm(&a) == self.norm(&b)) == same)
    }

    /// a term that is the human spelling of a class: \NN, List(\NN)
    fn class_term(&self, t: &Term) -> Option<Ty> {
        match t {
            Term::Var(n) => self.class_names.get(n).map(|c| kk(c)),
            Term::App(f, args) => match (&**f, args.iter().map(|a| self.class_term(a)).collect::<Option<Vec<Ty>>>()) {
                (Term::Var(n), Some(a)) => self.class_names.get(n).filter(|c| self.classes.get(*c) == Some(&a.len())).map(|c| Ty::K(c.clone(), a)),
                _ => None,
            },
            _ => None,
        }
    }

    pub fn elaborate(&mut self, t: &Term, env: &HashMap<String, Option<String>>) -> Check<Term> {
        Ok(match t {
            Term::Var(n) => match env.get(n) {
                Some(Some(s)) => var(s),
                Some(None) => t.clone(),
                None => {
                    self.named_symbol(n)?;
                    t.clone()
                }
            },
            Term::App(f, args) if self.over_domain(f, args) => {
                // forall x in D . φ over a domain: a statement with the symbol x, which the quantifier binds
                let (n, d, b) = match &args[0] {
                    Term::Lam(ps, b) => (&ps[0].0, ps[0].1.as_ref().unwrap(), b),
                    _ => unreachable!(),
                };
                let s = self.symbol(n, d, true)?;
                let mut e = env.clone();
                e.insert(n.clone(), Some(s.clone()));
                app(if **f == var("hum:forall") { "∀Ω" } else { "∃Ω" }, vec![var(&s), self.elaborate(b, &e)?])
            }
            Term::App(f, args) if args.len() == 2 && self.compared(f, args).is_some() => var(if self.compared(f, args) == Some(true) { "⊤" } else { "⊥" }),
            Term::App(f, args) => {
                let f2 = self.elaborate(f, env)?;
                let args = if (**f == var("hum:setb")) && args.len() == 3 { &args[..2] } else { &args[..] };
                Term::App(Box::new(f2), args.iter().map(|a| self.elaborate(a, env)).collect::<Check<Vec<_>>>()?)
            }
            Term::Lam(ps, b) => {
                let mut e = env.clone();
                e.extend(ps.iter().map(|(n, _)| (n.clone(), None)));
                let (mut bs, mut body) = (vec![], (**b).clone());
                let around = self.locals.clone();
                for (n, c) in ps {
                    let c = match c {
                        Some(c) => Some(self.settle(c, env)?),
                        None => None,
                    };
                    loc_insert(&mut self.locals, n, c.clone().unwrap_or(Ty::F));
                    bs.push((n.clone(), c));
                }
                for (n, c) in ps.iter().rev() {
                    if let Some((s, c)) = c.as_ref().and_then(|c| Some((label_set(c)?, c))) {
                        if ps.iter().any(|(m, _)| has_name(&s, m)) {
                            return Err(format!("the set of the binder {} uses the name of a binder beside it", n));
                        }
                        body = app("hum:guarded", vec![Term::Str(label_text(c)), s, var(n), body]);
                    }
                }
                let body = self.elaborate(&body, &e);
                self.locals = around;
                Term::Lam(bs, Box::new(body?))
            }
            Term::Embed(names, b) if names.iter().any(|(_, d)| label_set(d).is_some()) => {
                // { x in S | φ } is { x in C | x ∈ S ∧ φ };  [{(sym "x") in S}] φ has a symbol with the domain S
                if let ([(n, d)], Term::App(f, a)) = (names.as_slice(), &**b) {
                    if (**f == var("setb") || **f == var("hum:setb")) && a.first() == Some(&var(n)) {
                        let s = label_set(d).unwrap();
                        if has_name(&s, n) {
                            return Err(format!("the set of the binder {} uses the name {}", n, n));
                        }
                        let c = self.settle(d, env)?;
                        self.specify(n, d, &c);
                        let phi = app("hum:and", vec![app("hum:member", vec![var(n), s.clone()]), a[1].clone()]);
                        let mut new = vec![a[0].clone(), phi];
                        if let Some(Term::Str(t)) = a.get(2) {
                            let set = label_text(d);
                            new.push(Term::Str(format!("member({}, {}) and ({})", n, set, t)));
                        }
                        self.specified = true;
                        let made = self.elaborate(&Term::Embed(vec![(n.clone(), c)], Box::new(Term::App(f.clone(), new))), env);
                        self.specified = false;
                        return made;
                    }
                }
                let mut e = env.clone();
                let mut seen: HashSet<&String> = HashSet::new();
                for (n, d) in names {
                    if !seen.insert(n) {
                        return Err(format!("name occupied: the embedded declaration names {} twice", n));
                    }
                    let s = self.labelled_symbol(n, d, env)?;
                    e.insert(n.clone(), Some(s));
                }
                Term::Embed(vec![], Box::new(self.elaborate(b, &e)?))
            }
            Term::Embed(names, b) => {
                if let ([(n, d)], Term::App(f, a)) = (names.as_slice(), &**b) {
                    if (**f == var("setb") || **f == var("hum:setb")) && a.first() == Some(&var(n)) && self.guarded(d) {
                        // { x in C | φ } over a class of codes: a guard, printed with the text of φ
                        self.wf(d)?;
                        let text = match a.get(2) {
                            Some(Term::Str(s)) => s.clone(),
                            _ => pp_term(&a[1]),
                        };
                        let guard = Term::Lam(vec![(n.clone(), Some(d.clone()))], Box::new(app("asⱽ", vec![a[1].clone()])));
                        let guard = self.elaborate(&guard, env)?;
                        let (label, text) = (Term::Str(n.clone()), Term::Str(text));
                        if !self.datum(d) {
                            return Ok(app("built_setᴰ", vec![label, text, guard]));
                        }
                        // φ about the symbol x too: when this statement is solved, the set is the finite set of its solutions
                        let s = self.symbol(n, d, true)?;
                        let mut e = env.clone();
                        e.insert(n.clone(), Some(s.clone()));
                        let phi = self.elaborate(&a[1], &e)?;
                        return Ok(app("setbᴰ", vec![label, text, guard, var(&s), phi]));
                    }
                }
                let mut m: HashMap<String, Option<String>> = HashMap::new();
                let binder = names.len() == 1
                    && matches!(&**b, Term::App(f, a) if (**f == var("setb") || **f == var("hum:setb")) && a.first() == Some(&var(&names[0].0)));
                for (n, d) in names {
                    if m.contains_key(n) {
                        return Err(format!("name occupied: the embedded declaration names {} twice", n));
                    }
                    if !self.specified {
                        self.specify(n, d, d);
                    }
                    let s = self.symbol(n, d, binder)?;
                    m.insert(n.clone(), Some(s));
                }
                let mut e = env.clone();
                e.extend(m);
                Term::Embed(vec![], Box::new(self.elaborate(b, &e)?))
            }
            Term::Asc(e, d) => match applied_to(e, "sym") {
                Some(a) if !env.contains_key("sym") && self.norm(d) != kk("Param") => match str_literal(a) {
                    None => return Err("name mismatch: the name of a symbol is written as a string literal:  (sym \"x\") in <class>".to_string()),
                    Some(n) => var(&self.labelled_symbol(&n, d, env)?),
                },
                _ if has_label(d) => {
                    // e in S, e in S -> T
                    let c = self.settle(d, env)?;
                    let (ps, body) = self.with_labels(d, &[], e)?;
                    let classes = chain(&c).0;
                    let body = if ps.is_empty() { body } else { Term::Lam(ps.into_iter().zip(classes).map(|(p, k)| (p, Some(k))).collect(), Box::new(body)) };
                    Term::Asc(Box::new(self.elaborate(&body, env)?), c)
                }
                _ => Term::Asc(Box::new(self.elaborate(e, env)?), d.clone()),
            },
            _ => t.clone(),
        })
    }

    /// a name that is declared with a set as its domain is specified over d: the set has to contain d (docs/spec Definition 13.2 (a), (b))
    fn specify(&mut self, n: &str, d: &Ty, c: &Ty) {
        let declared = match self.labelled.get(n) {
            Some(l) if self.program.contains_key(n) && l != d => match label_set(l) {
                Some(s) => (label_text(l), s),
                None => return,
            },
            _ => return,
        };
        let x = "x′".to_string();
        let inside = app("hum:member", vec![var(&x), declared.1]);
        let holds = match label_set(d) {
            Some(s) => app("⇒Ω", vec![app("hum:member", vec![var(&x), s]), inside]),
            None => inside,
        };
        let every = Term::Asc(Box::new(var("everyᴷ")), Ty::K("Dset".to_string(), vec![c.clone()]));
        let all = app("hum:forall", vec![Term::Lam(vec![(x, Some(c.clone()))], Box::new(holds)), every]);
        let here = if label_set(d).is_some() { label_text(d) } else { self.hum_class_name(d) };
        self.duties.push((format!("{} ranges over {} here, which is not inside {}, the set of its declaration", self.hum_name(n), here, declared.0), all));
    }

    /// the human name of a class, as it is written in a program
    fn hum_class_name(&self, d: &Ty) -> String {
        self.class_names.iter().filter(|(_, c)| kk(c) == *d).map(|(h, _)| h.clone()).min().unwrap_or_else(|| show_type(d))
    }

    /// the symbol of an ascribed name; the domain may be a set, which mentions no free parameter
    fn labelled_symbol(&mut self, n: &str, d: &Ty, env: &HashMap<String, Option<String>>) -> Check<String> {
        let c = self.settle(d, env)?;
        self.specify(n, d, &c);
        if label_set(d).is_none() {
            return self.symbol(n, &c, false);
        }
        let set = self.set_of_label(d, env)?.1;
        self.ground_label(n, &set)?;
        self.symbol_in(n, &c, false, Some((show_type(d), set)))
    }

    fn ground_label(&self, n: &str, set: &Term) -> Check<()> {
        if self.symbolic(&vec![], set, &[]) {
            return Err(format!("the domain of the free parameter {} mentions a free parameter", n));
        }
        Ok(())
    }

    /// every use of `unknown` in the definition of `name` names it by its literal
    fn placeholders(&self, name: &str, t: &Term) -> Check<()> {
        if let Some(a) = applied_to(t, "unknown") {
            return match str_literal(a) {
                Some(l) if self.names(name, &l) => Ok(()),
                _ => Err(self.mismatch(name, "unknown")),
            };
        }
        match t {
            Term::Var(n) if n == "unknown" => Err(self.mismatch(name, "unknown")),
            Term::App(f, args) => {
                self.placeholders(name, f)?;
                args.iter().try_for_each(|a| self.placeholders(name, a))
            }
            Term::Lam(_, b) | Term::Quote(b, _) => self.placeholders(name, b),
            _ => Ok(()),
        }
    }

    /// does the checked body contain a statement, or a function of the program with one?
    fn states_in(&self, t: &Term) -> bool {
        match t {
            Term::Quote(..) => true,
            Term::Var(n) => self.states.contains(n),
            Term::App(f, args) => self.states_in(f) || args.iter().any(|a| self.states_in(a)),
            Term::Lam(_, b) => self.states_in(b),
            _ => false,
        }
    }

    /// is `name` a free parameter, or a program symbol whose value needs the value of one?
    pub fn needs_free(&self, name: &str) -> bool {
        if self.is_free(name) {
            return true;
        }
        match self.taint.get(name) {
            Some(b) => *b,
            None => self.raw_taint.contains(name),
        }
    }

    /// does the (checked) term t mention a free parameter (or a symbol that needs one) — outside quoted statements?
    pub fn mentions(&self, t: &Term, bound: &HashSet<String>) -> bool {
        match t {
            Term::Var(n) => !bound.contains(n) && self.needs_free(n),
            // (the statement about the symbol of a set-builder is a code)
            Term::App(f, args) if **f == var("setbᴰ") && args.len() == 6 => args[..4].iter().any(|a| self.mentions(a, bound)),
            Term::App(f, args) => self.mentions(f, bound) || args.iter().any(|a| self.mentions(a, bound)),
            Term::Lam(ps, b) => {
                let mut bd = bound.clone();
                for (n, _) in ps {
                    bd.insert(n.clone());
                }
                self.mentions(b, &bd)
            }
            _ => false,
        }
    }

    pub fn is_prop(&self, t: &Ty) -> bool {
        self.norm(t) == prop_ty()
    }

    // ------------------------------------------------------------ declarations and facts
    pub fn declare(&mut self, name: &str, t: &Ty) -> Check<()> {
        let (ps, r) = chain(t);
        if r == kk("𝒦") {
            if ps.iter().any(|p| *p != kk("𝒦") && *p != kk(STATIC)) {
                return Err(format!("{}: a class constructor takes classes and static parameters only", name));
            }
            if ps.contains(&kk(STATIC)) {
                self.statics.insert(name.to_string(), ps.iter().map(|p| *p == kk(STATIC)).collect());
            }
            self.classes.insert(name.to_string(), ps.len());
            Ok(())
        } else if r == kk("𝒮") {
            self.formers.insert(name.to_string());
            Ok(())
        } else {
            self.wf(t)?;
            let old = self.sigs.entry(name.to_string()).or_default();
            if !old.contains(t) {
                old.push(t.clone());
            }
            Ok(())
        }
    }

    fn reindex(&mut self) {
        let mut idx: HashMap<Ty, Vec<Ty>> = HashMap::new();
        for (x, y) in &self.facts {
            idx.entry(self.norm(x)).or_default().push(y.clone());
        }
        self.fact_idx = idx;
    }

    /// returns Err(Err) for the exceptions of the host, Ok(Err(msg)) for class errors
    fn fact(&mut self, term: &Term) -> R<Check<()>> {
        if let Term::App(f, args) = term {
            if let Term::Var(h) = &**f {
                if self.formers.contains(h) {
                    let arg = |i: usize| -> R<&Term> { args.get(i).ok_or_else(|| Err::Parse("Prelude.!!: index too large".to_string())) };
                    return match h.as_str() {
                        "⊆" | "≣" => {
                            let a0 = arg(0)?;
                            let b0 = arg(1)?;
                            let ab = Checker::term_to_type(a0).and_then(|a| Checker::term_to_type(b0).map(|b| (a, b)));
                            let (a, b) = match ab {
                                Ok(x) => x,
                                Err(e) => return Ok(Err(e)),
                            };
                            if let Err(e) = self.wf(&a).and_then(|_| self.wf(&b)) {
                                return Ok(Err(e));
                            }
                            if h == "⊆" {
                                self.facts.push((a, b));
                                self.reindex();
                                Ok(Ok(()))
                            } else {
                                match a {
                                    Ty::K(n, xs) if xs.is_empty() => {
                                        self.eqs.insert(n, b);
                                        self.reindex();
                                        Ok(Ok(()))
                                    }
                                    _ => parse_err("class equation: left side must be an atomic class"),
                                }
                            }
                        }
                        "↗" => match args.first() {
                            Some(Term::Var(n)) => {
                                if self.classes.get(n).copied().unwrap_or(0) >= 1 {
                                    self.cov.insert(n.clone());
                                    Ok(Ok(()))
                                } else {
                                    Ok(Err(format!("covariant: {} is not a class constructor", n)))
                                }
                            }
                            _ => Ok(Err("covariant:  is not a class constructor".to_string())),
                        },
                        "↪" => match args.first() {
                            Some(Term::Var(f)) => {
                                if self.sigs.contains_key(f) {
                                    self.coercions.push(f.clone());
                                    Ok(Ok(()))
                                } else {
                                    Ok(Err(format!("coercion {} is not declared", f)))
                                }
                            }
                            _ => Ok(Err("coercion  is not declared".to_string())),
                        },
                        "⊩" => match args.first() {
                            Some(Term::Var(f)) if self.sigs.contains_key(f) => {
                                self.instances.push(f.clone());
                                Ok(Ok(()))
                            }
                            _ => Ok(Err("a class record is registered by its name, after its declaration".to_string())),
                        },
                        _ => Ok(Err(format!("unknown statement {}", h))),
                    };
                }
            }
        }
        Ok(Err(format!("not a declared statement: {}", repr_term(term))))
    }

    // ------------------------------------------------------------ terms
    /// candidate (symbol, class) pairs for a head symbol
    fn entries_for(&self, hd: &str) -> Check<Vec<(String, Ty)>> {
        let default = vec![hd.to_string()];
        let names = self.overloads.get(hd).unwrap_or(&default);
        let mut out = vec![];
        for n in names {
            match self.sigs.get(n) {
                None if self.refused.contains(n) => return Err(format!("the declaration of {} is refused, so it has no value here", n)),
                None => return Err(format!("undeclared symbol {}", n)),
                Some(es) => {
                    for e in es {
                        out.push((n.clone(), e.clone()));
                    }
                }
            }
        }
        Ok(out)
    }

    /// apply a class `entry` to args [(class, term)].  -> (result class, new args, cost) or None
    fn try_apply(&self, entry: &Ty, args: &[(Ty, Term)]) -> Option<(Ty, Vec<Term>, i32)> {
        let (implicit, rest) = self.implicit(entry);
        if implicit.iter().any(|c| has_var(c)) {
            // the class that the result is declared to have goes first:  of_int(1) in Zmod(5)
            let seed = match (&*self.want.borrow(), result_after(rest, args.len())) {
                (Some(w), Some(r)) => self.do_match(&r, w, &Subst::new(), Mode::Eq),
                _ => None,
            };
            if let Some(r) = seed.and_then(|s| self.apply_with(&implicit, rest, args, s)) {
                return Some(r);
            }
        }
        self.apply_with(&implicit, rest, args, Subst::new())
    }

    /// the application of a function of class `entry` to the arguments, under a substitution, with the records that stand in front of them
    fn apply_with(&self, implicit: &[&Ty], entry: &Ty, args: &[(Ty, Term)], mut s: Subst) -> Option<(Ty, Vec<Term>, i32)> {
        let mut t = entry.clone();
        let mut cost = 0;
        let mut new: Vec<Term> = vec![];
        for (a_ty, term) in args {
            match self.norm(&t) {
                Ty::K(n, ps) if n == ARROW && ps.len() == 2 => {
                    let (p, r) = (&ps[0], &ps[1]);
                    match self.do_match(p, a_ty, &s, Mode::Pos) {
                        Some(s2) => {
                            s = s2;
                            new.push(term.clone());
                        }
                        None => match self.best_coercion(p, a_ty, &s) {
                            None => {
                                let (s1, x) = self.finite_set(p, a_ty, term, &s)?;
                                s = s1;
                                cost += 1;
                                new.push(x);
                            }
                            Some((cname, _)) if cname == "decideⱽ" && self.free_truth(term, a_ty) => {
                                if let Term::Var(n) = term {
                                    let x = self.hum_name(base_name(n));
                                    let why = format!("{} is a verdict, which may be undetermined, and here a truth value is needed:  {} == true  is one", x, x);
                                    *self.why.borrow_mut() = Some(why);
                                }
                                return None;
                            }
                            Some((cname, s1)) => {
                                s = s1;
                                cost += coercion_cost(&cname);
                                let statement = self.is_prop(p) && self.free_truth(term, a_ty);
                                new.push(if statement { Term::Quote(Box::new(term.clone()), vec![]) } else { Term::App(Box::new(var(&cname)), vec![term.clone()]) });
                            }
                        },
                    }
                    t = r.clone();
                }
                _ => return None,
            }
        }
        if !implicit.is_empty() {
            let mut recs = vec![];
            for c in implicit {
                if !args.is_empty() && !bound_vars(c, &s) {
                    *self.why.borrow_mut() = Some("the class of the result is not determined by the arguments: say it with  in".to_string());
                    return None;
                }
                // once: a class variable of the declaration that is checked can have the name of one of the function
                match self.instance(&subst(c, &s, true)) {
                    Ok(r) => recs.push(r),
                    Err(e) => {
                        *self.why.borrow_mut() = Some(e);
                        return None;
                    }
                }
            }
            recs.append(&mut new);
            new = recs;
        }
        Some((subst(&t, &s, true), new, cost))
    }

    /// a set { a, b, … } of numbers where a finite set, Set α, is expected; a finite set or a mapping where a larger class of them is
    fn finite_set(&self, p: &Ty, got: &Ty, term: &Term, s: &Subst) -> Option<(Subst, Term)> {
        if matches!(self.norm(got), Ty::K(n, _) if n == FSET || n == MAP) {
            if !self.widen.get() {
                return None;
            }
            let w = subst(p, s, false);
            return if matches!(w, Ty::K(..)) && !has_var(&w) { self.fit(term, got, &w).map(|x| (s.clone(), x)) } else { None };
        }
        let d = self.set_elem(got)?;
        if !matches!(term, Term::Quote(e, _) if matches!(&**e, Term::App(f, _) if matches!(&**f, Term::Var(h) if ENUM.contains(&h.as_str())))) {
            return None;
        }
        match self.norm(p) {
            Ty::K(n, a) if n == FSET && a.len() == 1 => {
                let s1 = self.do_match(&a[0], &d, s, Mode::Pos)?;
                let x = self.fit(term, got, &subst(p, &s1, false))?;
                Some((s1, x))
            }
            _ => None,
        }
    }

    fn best_coercion(&self, p: &Ty, a_ty: &Ty, s: &Subst) -> Option<(String, Subst)> {
        let mut best: Option<(String, Ty, Subst)> = None;
        for cn in &self.coercions {
            for ce in self.sigs.get(cn).map(|v| v.as_slice()).unwrap_or(&[]) {
                let (cps, cr) = chain(ce);
                if cps.len() != 1 || !self.leq(a_ty, &cps[0]) {
                    continue;
                }
                if let Some(s1) = self.do_match(p, &subst(&cr, &Subst::new(), false), s, Mode::Pos) {
                    best = match best {
                        None => Some((cn.clone(), cr, s1)),
                        Some(b) => {
                            if self.leq(&cr, &b.1) {
                                Some((cn.clone(), cr, s1))
                            } else {
                                Some(b)
                            }
                        }
                    };
                }
            }
        }
        best.map(|(cn, _, s1)| (cn, s1))
    }

    fn resolve_app(&self, hd: &str, args: &[(Ty, Term)], label: &str) -> Check<(String, Ty, Vec<Term>)> {
        if let [(a, x), (b, y)] = args {
            // a finite set with a definition set: both are definition sets
            if let (Ty::K(n, p), Ty::K(m, q)) = (self.norm(a), self.norm(b)) {
                if n == FSET && m == DSET && self.leq(&p[0], &q[0]) && SET_WORDS.contains(&label.trim_start_matches("hum:")) {
                    if let Some(x) = self.fit(x, a, b) {
                        return self.resolve_app(hd, &[(b.clone(), x), (b.clone(), y.clone())], label);
                    }
                }
                // is a number an element of a finite set of another number class: a statement about its elements
                if label == "hum:member" && m == FSET && self.domain(a).is_some() && self.leq(&q[0], a) && !self.leq(a, &q[0]) {
                    if let Some(y) = self.fit(y, b, &set_of(a.clone())) {
                        return self.resolve_app(hd, &[(a.clone(), x.clone()), (set_of(a.clone()), y)], label);
                    }
                }
                // a finite set with { 1, 2 }, which has no declared class: both are finite sets
                if SET_WORDS.contains(&label.trim_start_matches("hum:")) {
                    if let (true, Some(x)) = (n == "Cls" && m == FSET, self.fit(x, a, b)) {
                        return self.resolve_app(hd, &[(b.clone(), x), (b.clone(), y.clone())], label);
                    }
                    if let (true, Some(y)) = (n == FSET && m == "Cls", self.fit(y, b, a)) {
                        return self.resolve_app(hd, &[(a.clone(), x.clone()), (a.clone(), y)], label);
                    }
                }
            }
        }
        let ents = self.entries_for(hd)?;
        let mut cands: Vec<(String, Ty, (Ty, Vec<Term>, i32))> = vec![];
        *self.why.borrow_mut() = None;
        // the declarations that hold for every class with a record are tried when no other one accepts the arguments, and then a finite set
        // or a mapping is taken for the element of a larger class
        for (general, widen) in [(false, false), (true, false), (false, true), (true, true)] {
            self.widen.set(widen);
            for (name, entry) in &ents {
                let (implicit, rest) = self.implicit(entry);
                if implicit.is_empty() != general {
                    if let Some(r) = self.try_apply(entry, args) {
                        cands.push((name.clone(), rest.clone(), r));
                    }
                }
            }
            if !cands.is_empty() {
                break;
            }
        }
        self.widen.set(false);
        if cands.is_empty() && args.first().map_or(false, |a| is_record_class(&a.0)) {
            // the records are given explicitly
            for (name, entry) in &ents {
                if let Some(r) = self.apply_with(&[], entry, args, Subst::new()) {
                    cands.push((name.clone(), entry.clone(), r));
                }
            }
        }
        // a declaration that takes all its arguments goes before one that waits for more
        let full = |c: &(String, Ty, (Ty, Vec<Term>, i32))| !matches!(self.norm(&c.2 .0), Ty::K(n, _) if n == ARROW);
        if cands.iter().any(|c| full(c)) {
            cands.retain(full);
        }
        if cands.is_empty() {
            if let Some(w) = self.why.borrow_mut().take() {
                return Err(w);
            }
            return Err(format!(
                "no declaration of {} accepts ({});  candidates: {}",
                spoken(label),
                comma_sep(&args.iter().map(|a| show_type(&a.0)).collect::<Vec<_>>()),
                comma_sep(&ents.iter().map(|(n, e)| format!("{} ∶ {}", n, show_type(e))).collect::<Vec<_>>())
            ));
        }
        let mn = cands.iter().map(|c| (c.2).2).min().unwrap();
        let cands2: Vec<&(String, Ty, (Ty, Vec<Term>, i32))> = cands.iter().filter(|c| (c.2).2 == mn).collect();
        let more_specific = |x: &(String, Ty, (Ty, Vec<Term>, i32)), y: &(String, Ty, (Ty, Vec<Term>, i32))| -> bool {
            let (p1, _) = chain(&x.1);
            let (p2, _) = chain(&y.1);
            let n = args.len().min(p1.len()).min(p2.len());
            p1.iter().take(n).zip(p2.iter().take(n)).all(|(a, b)| self.leq(a, b))
        };
        // among the declarations for every class with a record the first of the doc 2 row is taken:  A * B  of square matrices is the ring's
        let first;
        let cands2 = if best_general(self, &ents, &cands2) {
            first = vec![cands2[0]];
            first
        } else {
            cands2
        };
        let best: Vec<&&(String, Ty, (Ty, Vec<Term>, i32))> = cands2.iter().filter(|x| cands2.iter().all(|y| more_specific(x, y))).collect();
        let pool: Vec<&(String, Ty, (Ty, Vec<Term>, i32))> = if best.is_empty() { cands2.clone() } else { best.iter().map(|x| **x).collect() };
        if best.len() != 1 {
            let mut sigs: Vec<(String, Ty)> = vec![];
            for c in &pool {
                let s = (c.0.clone(), (c.2).0.clone());
                if !sigs.contains(&s) {
                    sigs.push(s);
                }
            }
            if sigs.len() != 1 {
                return Err(format!(
                    "ambiguous use of {}: {}",
                    spoken(label),
                    semi_sep(&cands2.iter().map(|c| format!("{} ∶ {}", c.0, show_type(&c.1))).collect::<Vec<_>>())
                ));
            }
        }
        let (name, _, (rt, new, _)) = pool[0].clone();
        Ok((name, rt, new))
    }

    /// the arguments of h with their classes.  An argument whose class it does not determine itself (zmod(3), []) gets the one that the
    /// declaration of h expects, given the class of the result and those of the other arguments
    fn directed_args(&self, loc: &Loc, h: &str, as_: &[Term], got: &[Check<(Ty, Term)>], want: &Option<Ty>) -> Option<Vec<(Ty, Term)>> {
        for (_, entry) in self.entries_for(h).ok()? {
            let (_, rest) = self.implicit(&entry);
            let ps = chain(rest).0;
            let mut s = Subst::new();
            if let (Some(w), Some(r)) = (want, result_after(rest, as_.len())) {
                match self.do_match(&r, w, &s, Mode::Eq) {
                    Some(s1) => s = s1,
                    None => continue,
                }
            }
            if ps.len() < as_.len() {
                continue;
            }
            // the arguments that determine their class and fit, then the others
            let mut known: Vec<Option<(Ty, Term)>> = vec![];
            for (r, p) in got.iter().zip(&ps) {
                let s1 = r.as_ref().ok().and_then(|(c, _)| self.do_match(p, c, &s, Mode::Pos));
                known.push(if s1.is_some() { r.as_ref().ok().cloned() } else { None });
                s = s1.unwrap_or(s);
            }
            if known.iter().all(|k| k.is_some()) {
                continue;
            }
            let mut out = vec![];
            for ((k, p), a) in known.into_iter().zip(&ps).zip(as_) {
                let c = subst(p, &s, false);
                match k {
                    Some(x) => out.push(x),
                    None if bound_vars(p, &s) && !has_empty(&c) => match self.synth_in(loc, a, &c) {
                        Ok(x) => out.push(x),
                        Err(_) => break,
                    },
                    None => break,
                }
            }
            if out.len() == as_.len() {
                return Some(out);
            }
        }
        // the result may still go through a coercion:  z == zmod(3)  is a truth value, declared to be a statement
        want.as_ref().and_then(|_| self.directed_args(loc, h, as_, got, &None))
    }

    /// the class of a term that is declared to be in the class `want`
    pub fn synth_in(&self, loc: &Loc, t: &Term, want: &Ty) -> Check<(Ty, Term)> {
        *self.want.borrow_mut() = Some(want.clone());
        let r = self.synth(loc, t);
        *self.want.borrow_mut() = None;
        r
    }

    pub fn synth(&self, loc: &Loc, t: &Term) -> Check<(Ty, Term)> {
        let want = self.want.borrow_mut().take();
        if !matches!(t, Term::App(..) | Term::Lam(..)) {
            return self.infer(loc, t, want);
        }
        if let Some(m) = self.memo.borrow().as_ref() {
            if let Some((_, r)) = m.known.get(&(t as *const Term)).and_then(|v| v.iter().find(|(w, _)| *w == want)) {
                return r.clone();
            }
        }
        let r = self.infer(loc, t, want.clone());
        if let Some(m) = self.memo.borrow_mut().as_mut() {
            let n = r.as_ref().map_or(1, |x| nodes(&x.1, MEMO_NODES));
            if want.is_some() || n <= MEMO_SMALL {
                if m.size + n > MEMO_NODES {
                    m.known.clear();
                    m.size = 0;
                }
                m.size += n;
                m.known.entry(t as *const Term).or_default().push((want, r.clone()));
            }
        }
        r
    }

    fn infer(&self, loc: &Loc, t: &Term, want: Option<Ty>) -> Check<(Ty, Term)> {
        match t {
            Term::Num(s) => Ok((num_class(s), t.clone())),
            Term::Chr(_) => Ok((kk("𝕮"), t.clone())),
            Term::Str(_) => Ok((kk("𝕊"), t.clone())),
            Term::Var(n) => match loc_lookup(loc, n) {
                Some(ty) => Ok((ty.clone(), t.clone())),
                None => {
                    let ents = self.entries_for(n)?;
                    if ents.len() == 1 {
                        let (name, e) = &ents[0];
                        let (implicit, rest) = self.implicit(e);
                        if let (true, Some(w)) = (implicit.iter().any(|c| has_var(c)), &want) {
                            if let Some(s) = self.do_match(rest, w, &Subst::new(), Mode::Eq) {
                                if let Ok(recs) = implicit.iter().map(|c| self.instance(&subst(c, &s, true))).collect::<Check<Vec<_>>>() {
                                    return Ok((subst(rest, &s, true), Term::App(Box::new(var(name)), recs)));
                                }
                            }
                        }
                        if implicit.iter().any(|c| has_var(c)) {
                            return Err(format!("{} depends on the class of its argument: write it applied, (x ∶ class ↦ ({} x))", n, n));
                        }
                        if !implicit.is_empty() {
                            let recs = implicit.iter().map(|c| self.instance(c)).collect::<Check<Vec<_>>>()?;
                            return Ok((subst(rest, &Subst::new(), true), Term::App(Box::new(var(name)), recs)));
                        }
                        if self.is_free(name) && self.is_prop(e) {
                            return Ok((prop_ty(), Term::Quote(Box::new(var(name)), vec![]))); // a free statement
                        }
                        Ok((subst(e, &Subst::new(), true), var(name)))
                    } else {
                        Err(format!("{} is overloaded ({} declarations): use it applied to arguments", n, ents.len()))
                    }
                }
            },
            Term::Asc(e, ty) => {
                self.wf(ty)?;
                if **e == var(RECORD) {
                    // (𝔎 ∶ C): the record of the class C itself
                    return Ok((Ty::K(RECORD.to_string(), vec![ty.clone()]), self.record(ty)?));
                }
                let (got, term) = self.synth_in(loc, e, ty)?;
                let free = kk(FREE);
                if self.norm(&got) == free && self.norm(ty) != free {
                    // a cast: the code of a free value is read through the class (docs/spec Definition 7.3 (1))
                    return Ok((ty.clone(), Term::App(Box::new(var("castᴷ")), vec![self.record(ty)?, term])));
                }
                match self.fit(&term, &got, ty) {
                    Some(fixed) => Ok((ty.clone(), fixed)),
                    None => Err(format!("ascription: a term of class {} is not in {}", show_type(&got), show_type(ty))),
                }
            }
            Term::Lam(ps, body) => {
                let mut loc2 = loc.clone();
                let mut ptys = vec![];
                for (n, mty) in ps {
                    match mty {
                        None => return Err(format!("binder {} has no class: write ({} ∶ class ↦ …)", n, n)),
                        Some(ty) => {
                            self.wf(ty)?;
                            loc_insert(&mut loc2, n, ty.clone());
                            ptys.push(ty.clone());
                        }
                    }
                }
                let (rt, body2) = self.synth(&loc2, body)?;
                Ok((mk_chain(&ptys, rt), Term::Lam(ps.clone(), Box::new(body2))))
            }
            Term::Quote(..) => Ok((prop_ty(), t.clone())),
            Term::Embed(_, e) => {
                // what elaborate leaves of [{…}] φ
                let (c, body) = self.synth(loc, e)?;
                let n = self.norm(&c);
                if n != prop_ty() && n != bool_ty() && n != kk("Verdict") && self.set_elem(&n).is_none() {
                    return Err(format!("an embedded declaration stands in front of a statement or a set, not of a term of class {}", show_type(&c)));
                }
                Ok((c, body))
            }
            Term::App(f, as_) => {
                if let Term::Var(h) = &**f {
                    if h == "nat_gd" && as_.len() == 4 {
                        return Ok((kk("𝔔"), t.clone())); // a row of the table of a statement (quote.rs), in a translated program: checked before
                    }
                    if (ENUM.contains(&h.as_str()) || h == "hum:enum") && !loc_member(loc, h) {
                        if let Some(r) = self.enumeration(loc, as_, &want)? {
                            return Ok(r);
                        }
                    }
                }
                let quantified = match (&**f, as_.as_slice()) {
                    (Term::Var(h), [Term::Lam(ps, _), _, ..]) if (QUANT.contains(&h.as_str()) || h == "∃ₘ") && !loc_member(loc, h) => ps.len() == 1,
                    _ => false,
                };
                let head = match &**f {
                    Term::Var(h) if !loc_member(loc, h) => Some(h.as_str()),
                    _ => None,
                };
                let mut args = if quantified {
                    if let (Term::Var(h), [Term::Lam(ps, b), set]) = (&**f, as_.as_slice()) {
                        if h == "hum:forall" || h == "hum:exists" {
                            if let Some(r) = self.quantified_set(loc, h == "hum:forall", &ps[0], b, set)? {
                                return Ok(r);
                            }
                        }
                    }
                    let rest = as_[1..].iter().map(|a| self.synth(loc, a)).collect::<Check<Vec<_>>>()?;
                    let d = self.member_class(&rest[0].0);
                    let listed = matches!(self.norm(&rest[0].0), Ty::K(n, _) if n == "𝔏");
                    let lam = match &as_[0] {
                        Term::Lam(ps, b) => {
                            let c = ps[0].1.clone().or(d);
                            let body = if listed { (**b).clone() } else { app("asⱽ", vec![(**b).clone()]) };
                            Term::Lam(vec![(ps[0].0.clone(), c)], Box::new(body))
                        }
                        t => t.clone(),
                    };
                    let lam = Rc::new(lam);
                    if let Some(m) = self.memo.borrow_mut().as_mut() {
                        m.built.push(lam.clone());
                    }
                    let mut all = vec![self.synth(loc, &lam)?];
                    all.extend(rest);
                    all
                } else {
                    let got: Vec<Check<(Ty, Term)>> = as_.iter().map(|a| self.synth(loc, a)).collect();
                    // … the class that the result is declared to have goes down to the arguments, when they do not give it themselves
                    let undetermined = match (got.iter().all(|r| r.is_ok()), &want, head) {
                        (false, _, _) => true,
                        (true, Some(w), Some(h)) => {
                            let plain: Vec<(Ty, Term)> = got.iter().filter_map(|r| r.as_ref().ok().cloned()).collect();
                            *self.want.borrow_mut() = Some(w.clone());
                            let r = self.resolve_app(h, &plain, h);
                            self.want.borrow_mut().take();
                            r.map_or(true, |(_, rt, new)| self.fit(&Term::App(Box::new(var(h)), new), &rt, w).is_none())
                        }
                        _ => false,
                    };
                    let directed = if undetermined { head.and_then(|h| self.directed_args(loc, h, as_, &got, &want)) } else { None };
                    match directed {
                        Some(args) => args,
                        None => got.into_iter().collect::<Check<Vec<_>>>().map_err(|e| e + &entry_hint(&[t]))?,
                    }
                };
                if let Term::Var(h) = &**f {
                    if let Some((a, b)) = self.mapping(loc, h) {
                        return self.apply_map(&a, &b, var(h), &args);
                    }
                }
                match &**f {
                    Term::Var(h) if !loc_member(loc, h) => {
                        if h == "hum:if" && args.len() == 3 {
                            // the branches are truth values, verdicts or statements: the least class of them all
                            let cs: Vec<Ty> = args[1..].iter().map(|(c, _)| self.norm(c)).collect();
                            let truths = [prop_ty(), kk("Verdict"), bool_ty()];
                            if cs[0] != cs[1] && cs.iter().all(|c| truths.contains(c)) {
                                let kind = if cs.contains(&prop_ty()) { prop_ty() } else { kk("Verdict") };
                                for a in args[1..].iter_mut() {
                                    if let Some(x) = self.fit(&a.1, &a.0, &kind) {
                                        *a = (kind.clone(), x);
                                    }
                                }
                            }
                        }
                        if (h == "hum:==" || h == "hum:/=") && args.len() == 2 {
                            // two statements are equal when they have the same truth value: their definitions are transparent
                            let cs: Vec<Ty> = args.iter().map(|(c, _)| self.norm(c)).collect();
                            let verdict = kk("Verdict");
                            if cs.contains(&prop_ty()) && cs.contains(&verdict) {
                                // a statement and a verdict, which may be undetermined: is it that one of the three
                                let mut sides = vec![self.record(&verdict)?];
                                sides.extend(args.iter().zip(&cs).filter_map(|((c, x), k)| if *k == prop_ty() { Some(x.clone()) } else { self.fit(x, c, &verdict) }));
                                let same = app(if h == "hum:==" { "≐ⱽ" } else { "≠ⱽ" }, sides);
                                return Ok((prop_ty(), Term::Quote(Box::new(same), loc.clone())));
                            }
                            if cs.contains(&prop_ty()) && cs.iter().all(|c| *c == prop_ty() || *c == kk("𝔹")) {
                                let (name, rt, new) = self.resolve_app("hum:iff", &args, "hum:iff")?;
                                let same = self.statement(loc, &name, rt, new)?;
                                if h == "hum:==" {
                                    return Ok(same);
                                }
                                let (name, rt, new) = self.resolve_app("hum:prefix not", &[same], "hum:prefix not")?;
                                return self.statement(loc, &name, rt, new);
                            }
                            // two verdicts are equal when they are the same of the three
                            if cs.contains(&verdict) && cs.iter().all(|c| *c == bool_ty() || *c == verdict) {
                                let mut new = vec![self.record(&verdict)?];
                                new.extend(args.iter().filter_map(|(c, x)| self.fit(x, c, &verdict)));
                                return self.statement(loc, if h == "hum:==" { "≐ⱽ" } else { "≠ⱽ" }, verdict, new);
                            }
                        }
                        // an operation on a set of numbers and a symbol is a statement, or a set that depends on the symbol
                        let sets = args.iter().any(|(c, _)| self.set_elem(c).map_or(false, |d| d == Ty::F || self.domain(&d).is_some()));
                        if sets && args.iter().any(|(_, x)| self.symbolic(loc, x, &[])) {
                            if let Some(joined) = self.join_sets(h, &args)? {
                                if let Ok((name, rt, new)) = self.resolve_app(h, &joined, h) {
                                    return self.statement(loc, &name, rt, new);
                                }
                            }
                        }
                        *self.want.borrow_mut() = want;
                        let first = self.resolve_app(h, &args, h);
                        self.want.borrow_mut().take();
                        let found = match first {
                            Err(e) => match self.join_sets(h, &args)? {
                                None => Err(e),
                                Some(joined) => self.resolve_app(h, &joined, h),
                            },
                            ok => ok,
                        };
                        match found {
                            Err(e) => {
                                if (h == "setb" || h == "hum:setb") && args.len() == 2 {
                                    return Err(format!("the condition of a set is a statement, not a term of class {}", show_type(&args[1].0)));
                                }
                                match self.join_list(loc, t)? {
                                    None => Err(e + &entry_hint(&as_.iter().collect::<Vec<_>>())),
                                    Some(j) => Ok(j),
                                }
                            }
                            Ok((name, rt, new)) => self.statement(loc, &name, rt, new),
                        }
                    }
                    _ => {
                        let (ft, fterm) = self.synth(loc, f)?;
                        if let Ty::K(n, a) = self.norm(&ft) {
                            if n == MAP && a.len() == 2 {
                                return self.apply_map(&a[0], &a[1], fterm, &args);
                            }
                        }
                        match self.try_apply(&ft, &args) {
                            None => Err(format!(
                                "cannot apply a function of class {} to ({})",
                                show_type(&ft),
                                comma_sep(&args.iter().map(|a| show_type(&a.0)).collect::<Vec<_>>())
                            )),
                            Some((r, new, _)) => Ok((r, Term::App(Box::new(fterm), new))),
                        }
                    }
                }
            }
        }
    }

    /// forall x in S . φ, exists x in S . φ over a set S of numbers: a statement when S is not written out, or when a symbol occurs; None otherwise.
    /// Without a parameter the evaluation of the quantifier helps to decide it
    fn quantified_set(&self, loc: &Loc, universal: bool, x: &(String, Option<Ty>), body: &Term, set: &Term) -> Check<Option<(Ty, Term)>> {
        let (c, st) = self.synth(loc, set)?;
        if let Ty::K(n, a) = self.norm(&c) {
            if n == "𝔏" && a.len() == 1 && self.domain(&a[0]).is_some() && self.symbolic(loc, &st, &[]) {
                // a list of numbers that depends on a symbol: the set of its elements
                let set = Rc::new(app("hum:enum", vec![set.clone()]));
                if let Some(m) = self.memo.borrow_mut().as_mut() {
                    m.built.push(set.clone());
                }
                return self.quantified_set(loc, universal, x, body, &set);
            }
        }
        let known = |d: &Ty| self.domain(d).is_some() || self.datum(d);
        // a finite set or a definition set: a statement when a symbol occurs in it or in the condition, else a verdict (lib/finset.imo)
        let guarded = matches!(self.norm(&c), Ty::K(n, a) if (n == FSET || n == DSET) && a.len() == 1 && known(&a[0]));
        let d = match self.set_elem(&c).or_else(|| if guarded { self.member_class(&c) } else { None }) {
            Some(d) if known(&d) => x.1.clone().unwrap_or(d),
            _ => return Ok(None),
        };
        if !known(&d) {
            return Ok(None);
        }
        let written = matches!(&st, Term::Quote(e, _) if matches!(&**e, Term::App(f, _) if matches!(&**f, Term::Var(h) if ENUM.contains(&h.as_str()))));
        let lam = |b: Term| Rc::new(Term::Lam(vec![(x.0.clone(), Some(d.clone()))], Box::new(b)));
        let keep = |t: &Rc<Term>| {
            if let Some(m) = self.memo.borrow_mut().as_mut() {
                m.built.push(t.clone());
            }
        };
        let plain = lam(body.clone());
        keep(&plain);
        let (_, bt) = self.synth(loc, &plain)?;
        let symbolic = self.symbolic(loc, &st, &[]) || self.symbolic(loc, &bt, &[]);
        if (written || guarded) && !symbolic {
            return Ok(None);
        }
        let statement = self.over_set(loc, universal, &x.0, &d, set, body)?;
        if symbolic {
            return Ok(Some(statement));
        }
        let verdict = lam(app("asⱽ", vec![body.clone()]));
        keep(&verdict);
        let args = [self.synth(loc, &verdict)?, (c, st)];
        Ok(Some(match self.resolve_app(if universal { "∀ᶜ" } else { "∃ᶜ" }, &args, "") {
            Ok((name, _, new)) => (prop_ty(), app("refineᶜ", vec![statement.1, app(&name, new)])),
            Err(_) => statement,
        }))
    }

    /// the checked application (name new…) of class rt — marked as a quoted statement (class Ω) when it is one
    fn statement(&self, loc: &Loc, name: &str, rt: Ty, new: Vec<Term>) -> Check<(Ty, Term)> {
        let elem = self.set_elem(&rt);
        if name == "setbᴰ" {
            // the statement about the symbol is written as a code, with the variables around the set-builder
            let mut new = new;
            if let Some(phi) = new.pop() {
                new.push(if matches!(phi, Term::Quote(..)) { phi } else { Term::Quote(Box::new(phi), loc.clone()) });
            }
            return Ok((rt, Term::App(Box::new(var(name)), new)));
        }
        if QUANTIFY.contains(&name) {
            if !matches!(&new[0], Term::Var(x) if self.is_free(x) && !loc_member(loc, x)) {
                return Err("a quantifier binds a symbol:  forall x in <Class> . statement".to_string());
            }
            return Ok((rt, Term::Quote(Box::new(Term::App(Box::new(var(name)), new)), loc.clone())));
        }
        let name = if ENUM.contains(&name) { self.enum_name(elem.as_ref()) } else { name };
        if SETS.contains(&name) || (elem.is_some() && self.program.contains_key(name)) {
            // a set is its code, simplified as a statement is
            if name == "setb" && !matches!(&new[0], Term::Var(x) if self.is_free(x) && !loc_member(loc, x)) {
                return Err("the first part of a set-builder is a symbol:  { x in <Class> | statement }".to_string());
            }
            if let Some(d) = &elem {
                if *d != Ty::F {
                    self.check_domain(d, "a set has its elements in")?;
                }
            }
            return Ok((rt, Term::Quote(Box::new(Term::App(Box::new(var(name)), new)), loc.clone())));
        }
        Ok(self.relation(loc, name, rt, new))
    }

    /// the class of the elements of a set class (Cls D); None for any other class
    pub fn set_elem(&self, c: &Ty) -> Option<Ty> {
        match self.norm(c) {
            Ty::K(n, a) if (n == "Cls" || n == CODED) && a.len() == 1 => Some(a[0].clone()),
            _ => None,
        }
    }

    /// the class of a checked term: the records that stand in front of the arguments are left out, as they are when it is written
    pub fn class_of(&self, loc: &Loc, t: &Term) -> Option<Ty> {
        self.synth(loc, &self.written(t)).ok().map(|x| x.0)
    }

    fn written(&self, t: &Term) -> Term {
        match t {
            Term::App(f, args) => {
                let k = match &**f {
                    Term::Var(h) => self.records_of(h, args.len()),
                    _ => 0,
                };
                Term::App(Box::new(self.written(f)), args[k..].iter().map(|a| self.written(a)).collect())
            }
            Term::Lam(ps, b) => Term::Lam(ps.clone(), Box::new(self.written(b))),
            Term::Quote(b, _) => self.written(b),
            _ => t.clone(),
        }
    }

    /// the number of records in front of the n arguments of the checked application of h
    pub fn records_of(&self, h: &str, n: usize) -> usize {
        let ks = self.sigs.get(h).map(|v| v.as_slice()).unwrap_or(&[]).iter().map(|e| self.implicit(e).0.len()).filter(|k| *k <= n);
        ks.max().unwrap_or(0)
    }

    /// the number of the values of a class, when it is known to be at most a million
    pub fn size(&self, t: &Ty) -> Option<u64> {
        let few = |n: u64| if n <= 1_000_000 { Some(n) } else { None };
        match self.norm(t) {
            Ty::K(n, a) => match (n.as_str(), a.as_slice()) {
                ("𝔹", []) => Some(2),
                ("Verdict" | "𝔒", []) => Some(3),
                ("Zmod", [Ty::K(m, _)]) => static_value(m).and_then(few),
                ("𝔓", [x, y]) => self.size(x)?.checked_mul(self.size(y)?).and_then(few),
                ("Sum", [x, y]) => self.size(x)?.checked_add(self.size(y)?).and_then(few),
                ("Set", [x]) => self.size(x).filter(|k| *k < 20).map(|k| 1 << k),
                _ => None,
            },
            _ => None,
        }
    }

    /// is c a class of finite sets of finite sets … whose innermost elements are none or pure sets?
    fn pure_set(&self, c: &Ty) -> bool {
        match self.norm(c) {
            Ty::F => true,
            Ty::K(n, a) => (n == HF && a.is_empty()) || ((n == FSET || n == "Cls") && a.len() == 1 && self.pure_set(&a[0])),
            _ => false,
        }
    }

    /// the class of the elements of a set, a list, or a class of any other kind of collection
    fn member_class(&self, c: &Ty) -> Option<Ty> {
        match self.norm(c) {
            Ty::K(n, a) if a.len() == 1 && ["Cls", DSET, FSET, "𝔏"].contains(&n.as_str()) => Some(a[0].clone()),
            _ => None,
        }
    }

    /// the class of a function-like value that is a mapping, Map α β
    fn mapping(&self, loc: &Loc, h: &str) -> Option<(Ty, Ty)> {
        let c = match loc_lookup(loc, h) {
            Some(c) => c.clone(),
            None => match self.sigs.get(h).map(|v| v.as_slice()) {
                Some([c]) => c.clone(),
                _ => return None,
            },
        };
        match self.norm(&c) {
            Ty::K(n, a) if n == MAP && a.len() == 2 => Some((a[0].clone(), a[1].clone())),
            _ => None,
        }
    }

    /// the application of a mapping to an argument (docs/spec Definition 9.4)
    fn apply_map(&self, a: &Ty, b: &Ty, f: Term, args: &[(Ty, Term)]) -> Check<(Ty, Term)> {
        match args {
            [(c, x)] => match self.fit(x, c, a) {
                Some(x) => Ok((b.clone(), Term::App(Box::new(var("apᴹ")), vec![self.record(a)?, self.record(b)?, f, x]))),
                None => Err(format!("a mapping on {} is applied to an argument of class {}", show_type(a), show_type(c))),
            },
            _ => Err("a mapping is applied to one argument".to_string()),
        }
    }

    /// the symbol of an enumeration of elements of class d: elements of ℝ and ℝ[i] are compared by ≐ᴿ
    fn enum_name(&self, d: Option<&Ty>) -> &'static str {
        match d {
            Some(d) if *d != Ty::F && !self.leq(d, &num_ty()) => "enumᴿ",
            _ => "enum",
        }
    }

    /// one class D that all the parts (class of its elements, class, term) of a set term fit, and the terms made to fit; None when there is
    /// none.  The candidates are the classes of the parts, in their order, and the least class that contains them all.
    fn common(&self, els: &[(Ty, Ty, Term)]) -> Option<(Ty, Vec<Term>)> {
        let mut ds: Vec<Ty> = vec![];
        for (d, _, _) in els {
            if *d != Ty::F && !ds.contains(d) {
                ds.push(d.clone());
            }
        }
        // a truth value is a verdict, a verdict no truth value;  Set ⊥, the class of {}, is every class of sets
        ds.sort_by_key(|d| if *d == bool_ty() { 2 } else if *d == kk("Verdict") { 1 } else if is_open(d) { 1000 - class_size(d) } else { 0 });
        let mut j = ds.first().cloned();
        for d in ds.iter().skip(1) {
            j = j.and_then(|x| self.join(&x, d));
        }
        ds.extend(j);
        for d in ds {
            let new: Option<Vec<Term>> =
                els.iter().map(|(_, c, x)| self.fit(x, c, &if self.set_elem(c).is_some() { set_of(d.clone()) } else { d.clone() })).collect();
            if let Some(new) = new {
                return Some((d, new));
            }
        }
        None
    }

    /// the arguments of an operation on sets (α ∈ S, S ∪ T, …) made to have one class of elements, those of a function with one declaration
    /// made to fit its classes; None when no argument is a set, or that is not possible
    fn join_sets(&self, hd: &str, args: &[(Ty, Term)]) -> Check<Option<Vec<(Ty, Term)>>> {
        if !args.iter().any(|(c, _)| self.set_elem(c).is_some()) {
            return Ok(None);
        }
        let ents = self.entries_for(hd)?;
        if !ents.iter().any(|(n, _)| SETS.contains(&n.as_str())) {
            let ps = chain(&ents[0].1).0;
            if ents.len() != 1 || ps.len() < args.len() || ps.iter().take(args.len()).any(has_var) {
                return Ok(None);
            }
            return Ok(args.iter().zip(&ps).map(|((c, x), p)| self.fit(x, c, p).map(|x| (p.clone(), x))).collect());
        }
        let els: Vec<(Ty, Ty, Term)> = args.iter().map(|(c, x)| (self.set_elem(c).unwrap_or_else(|| self.norm(c)), c.clone(), x.clone())).collect();
        Ok(self.common(&els).map(|(d, new)| {
            args.iter().zip(new).map(|((c, _), x)| (if self.set_elem(c).is_some() { set_of(d.clone()) } else { d.clone() }, x)).collect()
        }))
    }

    /// { a, b, … } whose elements meet in one class; None for a list that is not written out
    fn enumeration(&self, loc: &Loc, args: &[Term], want: &Option<Ty>) -> Check<Option<(Ty, Term)>> {
        let mut items: Vec<(Ty, Ty, Term)> = vec![];
        let mut tl = match args {
            [x] => x,
            _ => return Ok(None),
        };
        while let Term::App(f, xs) = tl {
            match &**f {
                Term::Var(h) if (h == "∷" || h == "hum:cons") && !loc_member(loc, h) && xs.len() == 2 => {
                    let (mut c, mut x) = match (self.synth(loc, &xs[0]), want.as_ref().and_then(|w| self.member_class(w))) {
                        (Err(_), Some(d)) => self.synth_in(loc, &xs[0], &d)?,
                        (r, _) => r?,
                    };
                    if let Some(d) = self.set_elem(&c) {
                        // the elements of a set of sets are finite sets
                        let s = Ty::K(FSET.to_string(), vec![d]);
                        match self.fit(&x, &c, &s) {
                            Some(y) => (c, x) = (s, y),
                            None => return Err(format!("an element of a set is a finite set, not {}", show_type(&c))),
                        }
                    }
                    items.push((self.norm(&c), c, x));
                    tl = &xs[1];
                }
                _ => break,
            }
        }
        if items.is_empty() || !(*tl == var("⊘") || *tl == var("hum:nil")) {
            return Ok(None);
        }
        // the elements of a set of a declared class of codes:  {true} in Cls(Verdict)
        let declared = want.as_ref().and_then(|w| self.member_class(w)).filter(|d| self.guarded(d) && !has_var(d));
        let fitted = declared.and_then(|d| Some((items.iter().map(|(_, c, x)| self.fit(x, c, &d)).collect::<Option<Vec<_>>>()?, d))).map(|(new, d)| (d, new));
        match fitted.or_else(|| self.common(&items)) {
            None => Err(format!(
                "the elements of a set have one class, not {}",
                comma_sep(&items.iter().map(|(_, c, _)| show_type(c)).collect::<Vec<_>>())
            )),
            Some((d, new)) => {
                let mut out = var("⊘");
                for x in new.into_iter().rev() {
                    out = Term::App(Box::new(var("∷")), vec![x, out]);
                }
                if self.guarded(&d) {
                    // a finite set over a class of codes is a value of Set
                    return Ok(Some((Ty::K(FSET.to_string(), vec![d.clone()]), Term::App(Box::new(var("to_set")), vec![self.record(&d)?, out]))));
                }
                self.statement(loc, "enum", set_of(d), vec![out]).map(Some)
            }
        }
    }

    /// the checked application (name new…) of class rt that is not a set
    /// has the function a real or complex argument?
    fn of_reals(&self, name: &str) -> bool {
        self.sigs.get(name).map_or(false, |v| v.len() == 1 && chain(&v[0]).0.iter().any(|p| self.domain(p).map_or(false, |k| k <= 1)))
    }

    fn relation(&self, loc: &Loc, name: &str, rt: Ty, new: Vec<Term>) -> (Ty, Term) {
        let app_t = Term::App(Box::new(var(name)), new.clone());
        let bound: HashSet<String> = loc_names(loc).into_iter().collect();
        let r = self.norm(&rt);
        if let (Some(k), true) = (["label_cls", "dom_cls"].iter().position(|n| *n == name), new.len() >= 4) {
            // the label of a set of numbers: its guard is the statement  ξ ∈ S
            let x = "ξ′".to_string();
            let d = self.set_elem(&self.class_of(loc, &new[2]).unwrap_or(Ty::F));
            let mut inner = loc.clone();
            loc_insert(&mut inner, &x, d.clone().unwrap_or(Ty::F));
            let member = Term::Quote(Box::new(app("∈ᶜ", vec![var(&x), new[2].clone()])), inner);
            let guard = Term::Lam(vec![(x, d)], Box::new(app("truthⱽ", vec![member])));
            let mut args = new.clone();
            args.insert(2, guard);
            return (rt, Term::App(Box::new(var(["label_in", "dom_in"][k])), args));
        }
        if (r == prop_ty() || r == bool_ty() || r == kk("Verdict")) && self.states.contains(name) && !loc_member(loc, name) && self.of_reals(name) {
            // a statement about its real arguments is read, not evaluated: their names decide less than their terms
            return (prop_ty(), Term::Quote(Box::new(app_t), loc.clone()));
        }
        if REL_R.contains(&name) && new.len() == 2 {
            return (prop_ty(), Term::Quote(Box::new(app_t), loc.clone()));
        }
        if is_conn_o(name) && self.is_prop(&rt) {
            return (prop_ty(), Term::Quote(Box::new(app_t), loc.clone()));
        }
        // a statement with a parameter where a truth value or a verdict is expected has none: the application is a statement too
        fn coerced(a: &Term) -> bool {
            matches!(a, Term::App(f, args) if matches!(&**f, Term::Var(h) if ["truthⱽ", "decide", "decideⱽ"].contains(&h.as_str())) || args.iter().any(coerced))
        }
        let open = |a: &Term| self.mentions(a, &bound) || ((conditional(a) || coerced(a)) && self.symbolic(loc, a, &[]));
        if (r == prop_ty() || r == bool_ty()) && new.iter().any(open) {
            return (prop_ty(), Term::Quote(Box::new(app_t), loc.clone()));
        }
        if r == kk("Verdict") && !["asⱽ", "truthⱽ"].contains(&name) && new.iter().any(|a| self.symbolic(loc, a, &[])) {
            return (prop_ty(), Term::Quote(Box::new(app_t), loc.clone()));
        }
        (rt, app_t)
    }

    /// a cons chain (a list literal) whose elements are truth values, verdicts and statements is a list of statements, or of verdicts when
    /// no statement is among them; one whose elements are sets is a list of sets with one class of elements.  None when neither is the case.
    fn join_list(&self, loc: &Loc, t: &Term) -> Check<Option<(Ty, Term)>> {
        // collect the chain
        let mut items: Vec<&Term> = vec![];
        let mut tl = t;
        loop {
            match tl {
                Term::App(f, xs) if xs.len() == 2 => match &**f {
                    Term::Var(h) if (h == "∷" || h == "hum:cons") && !loc_member(loc, h) => {
                        items.push(&xs[0]);
                        tl = &xs[1];
                    }
                    _ => break,
                },
                _ => break,
            }
        }
        if items.is_empty() || !self.sigs.contains_key("∷") {
            return Ok(None);
        }
        let mut el = vec![];
        for x in &items {
            el.push(self.synth(loc, x)?);
        }
        let (tc, tt) = self.synth(loc, tl)?;
        if tt == var("⊘") && el.iter().all(|(c, _)| self.set_elem(c).is_some()) {
            let els: Vec<(Ty, Ty, Term)> = el.iter().map(|(c, x)| (self.set_elem(c).unwrap_or(Ty::F), c.clone(), x.clone())).collect();
            return Ok(self.common(&els).map(|(d, new)| {
                let list = new.into_iter().rev().fold(tt, |l, x| Term::App(Box::new(var("∷")), vec![x, l]));
                (Ty::K("𝔏".to_string(), vec![set_of(d)]), list)
            }));
        }
        if tt == var("⊘") && el.iter().all(|(c, _)| self.domain(c).is_some()) && el.iter().any(|(c, _)| self.domain(c).map_or(false, |k| k <= 1)) {
            // numbers with a real or complex one among them: their class is ℝ or ℂ
            for d in ["ℝ", "ℝ[i]"] {
                let new: Option<Vec<Term>> = el.iter().map(|(c, x)| self.fit(x, c, &kk(d))).collect();
                if let Some(new) = new {
                    let list = new.into_iter().rev().fold(tt, |l, x| Term::App(Box::new(var("∷")), vec![x, l]));
                    return Ok(Some((Ty::K("𝔏".to_string(), vec![kk(d)]), list)));
                }
            }
            return Ok(None);
        }
        // truth values, verdicts and statements: the least class of them all
        let list = |k: &Ty| Ty::K("𝔏".to_string(), vec![k.clone()]);
        let among = |k: &Ty| el.iter().any(|(c, _)| self.norm(c) == *k) || self.norm(&tc) == list(k);
        let kind = if among(&prop_ty()) { prop_ty() } else { kk("Verdict") };
        if !among(&kind) || !self.leq(&tc, &list(&kind)) {
            return Ok(None);
        }
        // build from the last element outwards
        let mut out = tt;
        for (cl, x) in el.iter().rev() {
            match self.fit(x, cl, &kind) {
                Some(x) => out = Term::App(Box::new(var("∷")), vec![x, out]),
                None => return Ok(None),
            }
        }
        Ok(Some((list(&kind), out)))
    }

    /// a symbol whose values are truth values or verdicts: by itself it is a statement
    fn free_truth(&self, term: &Term, got: &Ty) -> bool {
        match term {
            Term::Var(n) => self.is_free(n) && !self.binders.borrow().contains(n) && [bool_ty(), kk("Verdict")].contains(&self.norm(got)),
            _ => false,
        }
    }

    /// term (of class got) made to fit the class want: as it is, through one coercion, element by element for a list or pair
    /// literal, or — for a λ — by fitting its body.  None when it does not fit.
    pub fn fit(&self, term: &Term, got: &Ty, want: &Ty) -> Option<Term> {
        if self.is_prop(want) && self.free_truth(term, got) {
            return Some(Term::Quote(Box::new(term.clone()), vec![]));
        }
        if let (Term::App(f, xs), true) = (term, is_open(got) && !has_var(want)) {
            // {} has every class of sets: a set, or a list, with an empty set in it gets the class that is wanted
            if let (Ty::K(n, g), Ty::K(m, w), [a, b]) = (self.norm(got), self.norm(want), xs.as_slice()) {
                let new = if n != m {
                    None
                } else if n == "𝔏" && **f == var("∷") {
                    Some(vec![self.fit(a, &g[0], &w[0])?, self.fit(b, got, want)?])
                } else if n == FSET && **f == var("to_set") {
                    let list = |d: &Ty| Ty::K("𝔏".to_string(), vec![d.clone()]);
                    Some(vec![self.record(&w[0]).ok()?, self.fit(b, &list(&g[0]), &list(&w[0]))?])
                } else {
                    None
                };
                if let Some(new) = new {
                    return Some(Term::App(f.clone(), new));
                }
            }
        }
        if self.leq(got, want) {
            return Some(term.clone());
        }
        if let Term::App(f, xs) = term {
            if **f == var("propⱽ") && self.leq(&kk("Verdict"), want) {
                return xs.first().cloned(); // a verdict, not its statement
            }
        }
        let g = self.norm(got);
        let w = self.norm(want);
        if let (Ty::K(a, _), Ty::K(b, _)) = (&g, &w) {
            if a == "Cls" && b == CODED {
                return Some(term.clone()); // the main of a translated program: the code of a set term
            }
        }
        // through one coercion
        let mut via: Option<Term> = None;
        for cn in &self.coercions {
            for ce in self.sigs.get(cn).map(|v| v.as_slice()).unwrap_or(&[]) {
                let (cps, cr) = chain(ce);
                if cps.len() == 1 && self.leq(got, &cps[0]) && self.leq(&cr, want) && !(cn == "decideⱽ" && self.free_truth(term, got)) {
                    via = Some(Term::App(Box::new(var(cn)), vec![term.clone()]));
                }
            }
        }
        if via.is_some() {
            return via;
        }
        // {a, b, …} and the operations on sets: each element made to fit
        if let (Term::Quote(e, loc), Some(ge), Some(we)) = (term, self.set_elem(&g), self.set_elem(&w)) {
            if let Term::App(f, xs) = &**e {
                if let Term::Var(h) = &**f {
                    if SETS.contains(&h.as_str()) && h != "setb" {
                        let is_enum = ENUM.contains(&h.as_str());
                        let to = |d: &Ty| if is_enum { Ty::K("𝔏".to_string(), vec![d.clone()]) } else { set_of(d.clone()) };
                        let new: Option<Vec<Term>> = xs.iter().map(|x| self.fit(x, &to(&ge), &to(&we))).collect();
                        let name = if is_enum { self.enum_name(Some(&we)) } else { h.as_str() };
                        return new.map(|new| Term::Quote(Box::new(Term::App(Box::new(var(name)), new)), loc.clone()));
                    }
                }
            }
        }
        if let (Some(ge), Ty::K(n, wa)) = (self.set_elem(&g), &w) {
            // the way from a set over a number class to a finite set (the bridge of docs/spec Proposition 8.5)
            let items = match term {
                Term::Quote(e, _) => match &**e {
                    Term::App(f, xs) if matches!(&**f, Term::Var(h) if ENUM.contains(&h.as_str())) => Some(xs[0].clone()),
                    _ => None,
                },
                _ => None,
            };
            let empty = items == Some(var("⊘"));
            let unit = kk(FREE);
            let nothing = |e: &Ty| Some(Term::App(Box::new(var("to_set")), vec![self.record(e).ok()?, var("⊘")]));
            if n == HF && empty {
                let sets = Ty::K(FSET.to_string(), vec![kk(FREE)]);
                return Some(Term::App(Box::new(var("hf_of")), vec![self.record(&sets).ok()?, nothing(&kk(FREE))?]));
            }
            if n == FSET {
                if empty {
                    return nothing(if has_var(&wa[0]) { &unit } else { &wa[0] });
                }
                let rec = self.record(&wa[0]).ok()?;
                if let Some(xs) = items {
                    let list = |d: &Ty| Ty::K("𝔏".to_string(), vec![d.clone()]);
                    if let Some(xs) = self.fit(&xs, &list(&ge), &list(&wa[0])) {
                        return Some(Term::App(Box::new(var("to_set")), vec![rec, xs]));
                    }
                }
                if self.leq(&ge, &wa[0]) || self.leq(&wa[0], &ge) {
                    return Some(Term::App(Box::new(var("cls_finite")), vec![rec, term.clone()]));
                }
            }
            if n == DSET && self.leq(&wa[0], &ge) {
                return Some(Term::App(Box::new(var("cls_dset")), vec![self.record(&wa[0]).ok()?, term.clone()]));
            }
        }
        if let (Ty::K(gn, ga), Ty::K(wn, wa)) = (&g, &w) {
            if gn == FSET && wn == FSET {
                // each element converted: { a, b } over a smaller class, written out or not
                if let Term::App(f, xs) = term {
                    if **f == var("to_set") && xs.len() == 2 {
                        let list = |d: &Ty| Ty::K("𝔏".to_string(), vec![d.clone()]);
                        if let Some(ys) = self.fit(&xs[1], &list(&ga[0]), &list(&wa[0])) {
                            return Some(Term::App(Box::new(var("to_set")), vec![self.record(&wa[0]).ok()?, ys]));
                        }
                    }
                }
                if ga[0] == Ty::F {
                    return Some(term.clone());
                }
                if self.leq(&ga[0], &wa[0]) {
                    return Some(Term::App(Box::new(var("convˢ")), vec![self.record(&ga[0]).ok()?, self.record(&wa[0]).ok()?, term.clone()]));
                }
            }
            if gn == MAP && wn == MAP && self.leq(&ga[0], &wa[0]) && self.leq(&ga[1], &wa[1]) {
                let recs = [&ga[0], &ga[1], &wa[0], &wa[1]].iter().map(|c| self.record(c)).collect::<Check<Vec<_>>>().ok()?;
                return Some(Term::App(Box::new(var("convᴹ")), [recs, vec![term.clone()]].concat()));
            }
            if gn == FSET && wn == HF && self.pure_set(&g) {
                return Some(Term::App(Box::new(var("hf_of")), vec![self.record(&g).ok()?, term.clone()]));
            }
            if gn == FSET && wn == DSET && self.leq(&ga[0], &wa[0]) {
                return Some(Term::App(Box::new(var("set_enum")), vec![self.record(&wa[0]).ok()?, term.clone()]));
            }
            if gn == FSET && wn == "Cls" && self.leq(&ga[0], &wa[0]) {
                return Some(Term::App(Box::new(var("cls_enum")), vec![self.record(&ga[0]).ok()?, term.clone()]));
            }
        }
        if *term == var("⊘") {
            if let Ty::K(n, _) = &w {
                if n == "𝔏" {
                    return Some(term.clone());
                }
            }
        }
        // a list or pair literal, element by element
        if let (Term::App(f, ab), Ty::K(gn, gargs), Ty::K(wn, wargs)) = (term, &g, &w) {
            if let (Term::Var(h), true) = (&**f, ab.len() == 2) {
                if gn == wn {
                    if h == "∷" && gn == "𝔏" {
                        if let Some(h2) = self.fit(&ab[0], &gargs[0], &wargs[0]) {
                            if let Some(t2) = self.fit(&ab[1], got, want) {
                                return Some(Term::App(Box::new(var("∷")), vec![h2, t2]));
                            }
                        }
                    }
                    if h == "⊗" && gn == "𝔓" {
                        if let Some(x) = self.fit(&ab[0], &gargs[0], &wargs[0]) {
                            if let Some(y) = self.fit(&ab[1], &gargs[1], &wargs[1]) {
                                return Some(Term::App(Box::new(var("⊗")), vec![x, y]));
                            }
                        }
                    }
                }
            }
        }
        // a lambda: fit its body
        if let Term::Lam(ps, b) = term {
            let n = ps.len();
            let (pg, rg) = chain(&g);
            let (pw, rw) = chain(&w);
            if pg.len() >= n && pw.len() >= n && pg.iter().take(n).zip(pw.iter().take(n)).all(|(x, y)| self.leq(y, x)) {
                let rest_g = mk_chain(&pg[n..], rg);
                let rest_w = mk_chain(&pw[n..], rw);
                return self.fit(b, &rest_g, &rest_w).map(|nb| Term::Lam(ps.clone(), Box::new(nb)));
            }
        }
        None
    }

    /// after checking: which program symbols need the value of a free parameter (the least fixed point over their checked bodies)
    pub fn settle_taint(&mut self, defs: &[(String, Vec<String>, Term)]) {
        let defs: Vec<_> = defs.iter().filter(|(n, _, _)| !self.is_free(n)).collect();
        self.taint = defs.iter().map(|(n, _, _)| (n.clone(), false)).collect();
        loop {
            let mut changed = false;
            for (n, ps, body) in &defs {
                if !self.taint.get(n).copied().unwrap_or(false) {
                    let bound: HashSet<String> = ps.iter().cloned().collect();
                    if self.mentions(body, &bound) {
                        self.taint.insert(n.clone(), true);
                        changed = true;
                    }
                }
            }
            if !changed {
                break;
            }
        }
    }

    // ------------------------------------------------------------ statements
    /// check one statement; the checker keeps the effects it has before an error (as Python's checker does) and the resolved
    /// statement or the class error is returned (None: the statement is as it was written).  `Err` is an exception of the host.
    pub fn check_statement(&mut self, st: &Stmt, trusted: bool) -> R<Check<Option<Stmt>>> {
        if let (Stmt::Def(name, _, _), false) = (st, trusted) {
            if self.refused.contains(name) {
                return Ok(Ok(None)); // the error of its declaration is reported
            }
        }
        let checked = self.check_one(st, trusted);
        if let (Stmt::Decl(name, _), Ok(Err(_))) = (st, &checked) {
            if !self.sigs.contains_key(name) {
                self.refused.insert(name.clone());
            }
        }
        checked
    }

    fn check_one(&mut self, st: &Stmt, trusted: bool) -> R<Check<Option<Stmt>>> {
        match st {
            Stmt::Decl(name, ty) => {
                if !trusted && name.chars().any(|c| ('₀'..='₉').contains(&c)) {
                    self.human.entry(name.clone()).or_insert_with(|| name.chars().map(ascii_digit).collect()); // z₁ of the spec notation is z1
                }
                let plain;
                let mut stated: Option<Stmt> = None;
                let ty = if !trusted && has_label(ty) {
                    plain = match self.settle(ty, &HashMap::new()) {
                        Ok(c) => c,
                        Err(e) => return Ok(Err(e)),
                    };
                    self.labelled.insert(name.clone(), ty.clone());
                    if let Some(p) = self.program.get_mut(name) {
                        p.0 = plain.clone();
                    }
                    stated = Some(Stmt::Decl(name.clone(), plain.clone()));
                    if self.is_free(name) && label_set(ty).is_some() {
                        let set = match self.set_of_label(ty, &HashMap::new()).and_then(|(_, s)| self.ground_label(name, &s).map(|_| s)) {
                            Ok(s) => s,
                            Err(e) => return Ok(Err(e)),
                        };
                        stated = Some(Stmt::Decl(name.clone(), label_class(&pp_term(&set), set.clone())));
                        self.guards.insert(name.clone(), (show_type(ty), set));
                    }
                    &plain
                } else {
                    ty
                };
                if let Err(e) = self.declare(name, ty) {
                    return Ok(Err(e));
                }
                if !trusted && self.undefined.contains(name) {
                    let h = self.hum_name(name);
                    return Ok(Err(format!(
                        "{} is declared and never defined; every declaration needs a definition:  sym \"{}\"  makes it a free parameter, unknown \"{}\" a placeholder",
                        name, h, h
                    )));
                }
                if !trusted && self.is_free(name) {
                    if self.program.get(name).map_or(1, |p| p.1) > 1 {
                        return Ok(Ok(None)); // its second definition reports  name occupied
                    }
                    if self.sigs.get(name).map_or(0, |v| v.len()) > 1 {
                        return Ok(Err(format!("{} is a free parameter, and a free parameter has one class", name)));
                    }
                    match self.check_symbol(ty) {
                        Err(e) => return Ok(Err(e)),
                        Ok(k) => self.free.iter_mut().filter(|u| u.0 == *name).for_each(|u| u.1 = Some(k)),
                    }
                }
                Ok(Ok(stated))
            }
            Stmt::Fact(t) => match self.fact(t)? {
                Err(e) => Ok(Err(e)),
                Ok(()) => Ok(Ok(None)),
            },
            Stmt::Def(name, _, _) if self.unchecked && !trusted && !self.is_free(name) => {
                self.defined.insert(name.clone());
                Ok(Ok(None))
            }
            Stmt::Def(name, params, body) => {
                if self.defined.contains(name) {
                    if self.is_free(name) {
                        return Ok(Err(format!("name occupied: {} is a free parameter of the project, or already defined, and is defined again", name)));
                    }
                    return Ok(Err(format!("{} is defined twice", self.hum_name(name))));
                }
                if !self.sigs.contains_key(name) {
                    return Ok(Err(format!("{} is defined before it is declared:  write  {} ∶ <class>  first", name, name)));
                }
                self.defined.insert(name.clone());
                if trusted {
                    return Ok(Ok(None));
                }
                let domain = self.free.iter().find(|(n, _)| n == name).map(|(_, k)| *k);
                if let (Some(k), Some(a)) = (domain, applied_to(body, "sym")) {
                    // x ≔ (sym "x"): x is bound to the symbol σ(x, its class)
                    if !params.is_empty() && k.is_some() {
                        return Ok(Err(format!("{} is a free parameter, and a free parameter takes no parameters", name)));
                    }
                    return Ok(match str_literal(a) {
                        Some(l) if self.names(name, &l) => Ok(Some(Stmt::Def(name.clone(), vec![], app("sym", vec![Term::Str(l)])))),
                        _ => Err(self.mismatch(name, "sym")),
                    });
                }
                let labels = self.labelled.get(name).cloned();
                let with = match labels.map(|c| self.with_labels(&c, params, body)) {
                    None => None,
                    Some(Ok(w)) => Some(w),
                    Some(Err(e)) => return Ok(Err(e)),
                };
                let (params, body) = with.as_ref().map_or((params, body), |w| (&w.0, &w.1));
                let env = params.iter().map(|p| (p.clone(), None)).collect();
                self.locals = vec![];
                if let Some([c]) = self.sigs.get(name).map(|v| v.as_slice()) {
                    let classes = chain(c).0;
                    for (p, k) in params.iter().zip(classes) {
                        loc_insert(&mut self.locals, p, k);
                    }
                }
                let elaborated = self.elaborate(body, &env);
                self.locals = vec![];
                let body = &match elaborated {
                    Ok(b) => b,
                    Err(e) => return Ok(Err(e)),
                };
                let entries = self.sigs.get(name).cloned().unwrap_or_default();
                let mut out: Option<Option<Stmt>> = None;
                for entry in &entries {
                    let mut checked = self.check_entry(name, params, body, entry);
                    loop {
                        let wanted = std::mem::take(&mut *self.pending.borrow_mut());
                        if wanted.is_empty() {
                            break;
                        }
                        for (x, d) in wanted {
                            if let Err(e) = self.symbol(&x, &d, true) {
                                return Ok(Err(e));
                            }
                        }
                        checked = self.check_entry(name, params, body, entry);
                    }
                    match checked {
                        Err(e) => return Ok(Err(e)),
                        Ok((recs, newbody)) => {
                            if out.is_none() {
                                let bound: HashSet<String> = params.iter().cloned().collect();
                                let t = self.mentions(&newbody, &bound);
                                self.taint.insert(name.clone(), t);
                                if !has_name(&newbody, name) && self.states_in(&newbody) {
                                    self.states.insert(name.clone());
                                }
                                if let Err(e) = self.placeholders(name, &newbody) {
                                    return Ok(Err(e));
                                }
                                out = Some(Some(Stmt::Def(name.clone(), [recs, params.clone()].concat(), newbody)));
                            }
                        }
                    }
                }
                Ok(match out {
                    Some(s) => Ok(s),
                    None => Err("no declaration".to_string()),
                })
            }
        }
    }

    fn check_entry(&self, name: &str, params: &[String], body: &Term, entry: &Ty) -> Check<(Vec<String>, Term)> {
        let (implicit, rest) = self.implicit(entry);
        let recs: Vec<(Ty, String)> = implicit.iter().map(|c| (self.norm(c), match c {
                    Ty::K(k, a) => format!("{}‹{}›", k, show_type(&a[0])),
                    _ => show_type(c),
                })).collect();
        *self.records.borrow_mut() = recs.clone();
        let names: Vec<String> = recs.into_iter().map(|r| r.1).collect();
        // a translated program writes the parameters for the records
        let written = !names.is_empty() && params.starts_with(&names);
        let front: Loc = if written { names.iter().cloned().zip(implicit.iter().map(|c| (*c).clone())).collect() } else { vec![] };
        let own = if written { &params[names.len()..] } else { params };
        let body = self.check_body(name, own, body, entry, rest, front);
        self.records.borrow_mut().clear();
        Ok((if written { vec![] } else { names }, body?))
    }

    fn check_body(&self, name: &str, params: &[String], body: &Term, entry: &Ty, rest: &Ty, front: Loc) -> Check<Term> {
        let (ps, r) = chain(rest);
        if params.len() > ps.len() {
            return Err(format!(
                "{} has {} parameters but its class {} has only {}",
                name,
                params.len(),
                show_type(entry),
                ps.len()
            ));
        }
        let mut loc = front;
        for (i, p) in params.iter().enumerate() {
            loc_insert(&mut loc, p, ps[i].clone());
        }
        let mut want = mk_chain(&ps[params.len()..], r);
        if let (Some((system, true)), "main") = (&self.system, name) {
            // the value of a statement under a formal theory is a statement about its models
            let relative = Ty::K("Rel".to_string(), vec![kk("Ω")]);
            if self.is_prop(&want) {
                return Err(format!("main: {} is a formal system, so the class of the result is {}, not {}", system, show_type(&relative), show_type(&want)));
            }
            if self.norm(&want) == relative {
                want = kk("Ω");
            }
        }
        let mut binders: HashSet<String> = params.iter().cloned().collect();
        bound_in(body, &mut binders);
        *self.binders.borrow_mut() = binders;
        *self.memo.borrow_mut() = Some(Memo::default());
        let result = self.synth_in(&loc, body, &want);
        *self.memo.borrow_mut() = None;
        let (got, newbody) = result?;
        if name == "main" && self.norm(&want) == kk("Verdict") && self.free_truth(&newbody, &got) {
            return Ok(app("truthⱽ", vec![Term::Quote(Box::new(newbody), vec![])])); // docs/spec Definition 13.3
        }
        match self.fit(&newbody, &got, &want) {
            None if self.norm(&got) == kk("Param") && self.symbol_domain(&want).is_some() => Err(self.mismatch(name, "sym")),
            None => Err(format!("{}: the body has class {} but {} was declared", name, show_type(&got), show_type(&want))),
            Some(fixed) => Ok(fixed),
        }
    }
}

/// the names that the λs of a term bind
fn bound_in(t: &Term, out: &mut HashSet<String>) {
    match t {
        Term::App(f, args) => {
            bound_in(f, out);
            args.iter().for_each(|a| bound_in(a, out));
        }
        Term::Lam(ps, b) => {
            out.extend(ps.iter().map(|p| p.0.clone()));
            bound_in(b, out);
        }
        Term::Asc(e, _) | Term::Quote(e, _) => bound_in(e, out),
        _ => {}
    }
}

// ---------------------------------------------------------------- substitutions of class variables
#[derive(Clone, Copy, PartialEq, Eq)]
enum Mode {
    Pos,
    Neg,
    Eq,
}

impl Mode {
    fn flip(self) -> Mode {
        match self {
            Mode::Pos => Mode::Neg,
            Mode::Neg => Mode::Pos,
            Mode::Eq => Mode::Eq,
        }
    }
}

/// class variable -> class, small and persistent (cloned on change)
#[derive(Clone, Default)]
struct Subst(Vec<(String, Ty)>);

impl Subst {
    fn new() -> Subst {
        Subst(vec![])
    }
    fn get(&self, n: &str) -> Option<&Ty> {
        self.0.iter().find(|e| e.0 == n).map(|e| &e.1)
    }
    fn insert(&self, n: &str, t: Ty) -> Subst {
        let mut v = self.0.clone();
        match v.iter_mut().find(|e| e.0 == n) {
            Some(e) => e.1 = t,
            None => v.push((n.to_string(), t)),
        }
        Subst(v)
    }
}

/// does a set stand in the place of a class in it?
fn has_label(c: &Ty) -> bool {
    label_set(c).is_some() || matches!(c, Ty::K(_, a) if a.iter().any(has_label))
}

/// does the name occur in the term?
fn has_name(t: &Term, x: &str) -> bool {
    match t {
        Term::Var(n) => n == x,
        Term::App(f, args) => has_name(f, x) || args.iter().any(|a| has_name(a, x)),
        Term::Lam(_, b) | Term::Asc(b, _) | Term::Embed(_, b) | Term::Quote(b, _) => has_name(b, x),
        _ => false,
    }
}

/// does the term contain a conditional on a statement?
fn conditional(t: &Term) -> bool {
    match t {
        Term::Var(n) => n == "⋔Ω",
        Term::App(f, args) => conditional(f) || args.iter().any(conditional),
        Term::Lam(_, b) => conditional(b),
        _ => false,
    }
}

/// the natural number that a static parameter is
fn static_value(n: &str) -> Option<u64> {
    match val_digits_small(&n.chars().rev().map(|c| u8::from(c == '1')).collect::<Vec<u8>>()) {
        Some((k, 0)) if k >= 0 => Some(k as u64),
        _ => None,
    }
}

/// the symbol of the name x that a set-builder { x in D | φ } binds
pub fn binder_name(x: &str, d: &Ty) -> String {
    format!("{}‹∈{}›", x, show_type(d))
}

pub fn is_binder(n: &str) -> bool {
    n.ends_with('›') && n.contains("‹∈")
}

/// the name x of a symbol x‹D› or x‹∈D› (any other name is its own)
fn ascii_digit(c: char) -> char {
    if ('₀'..='₉').contains(&c) { char::from(b'0' + (c as u32 - '₀' as u32) as u8) } else { c }
}

/// the name of a symbol of the program in the spec and the binary notation, where a digit belongs to a numeral: z₁ for z1
pub fn undigit(n: &str) -> String {
    n.chars().map(|c| if c.is_ascii_digit() { char::from_u32('₀' as u32 + (c as u32 - '0' as u32)).unwrap_or(c) } else { c }).collect()
}

/// a term, and a class, with some names replaced
pub fn rename(t: &Term, m: &HashMap<String, String>) -> Term {
    match t {
        Term::Var(n) => var(m.get(n).unwrap_or(n)),
        Term::App(f, args) => Term::App(Box::new(rename(f, m)), args.iter().map(|a| rename(a, m)).collect()),
        Term::Lam(ps, b) => Term::Lam(ps.iter().map(|(p, c)| (m.get(p).unwrap_or(p).clone(), c.as_ref().map(|c| rename_ty(c, m)))).collect(), Box::new(rename(b, m))),
        _ => t.clone(),
    }
}

fn rename_ty(t: &Ty, m: &HashMap<String, String>) -> Ty {
    match t {
        Ty::K(n, a) => Ty::K(m.get(n).unwrap_or(n).clone(), a.iter().map(|x| rename_ty(x, m)).collect()),
        _ => t.clone(),
    }
}

pub fn rename_stmt(s: &Stmt, m: &HashMap<String, String>) -> Stmt {
    let name = |n: &String| m.get(n).unwrap_or(n).clone();
    match s {
        Stmt::Def(n, ps, b) => Stmt::Def(name(n), ps.iter().map(name).collect(), rename(b, m)),
        Stmt::Decl(n, t) => Stmt::Decl(name(n), rename_ty(t, m)),
        Stmt::Fact(t) => Stmt::Fact(rename(t, m)),
    }
}

pub fn base_name(n: &str) -> &str {
    match n.find('‹') {
        Some(k) if n.ends_with('›') => &n[..k],
        _ => n,
    }
}

/// the raw term t with the free variable x renamed s
fn renamed(t: &Term, x: &str, s: &str) -> Term {
    match t {
        Term::Var(n) if n == x => var(s),
        Term::App(f, args) => Term::App(Box::new(renamed(f, x, s)), args.iter().map(|a| renamed(a, x, s)).collect()),
        Term::Lam(ps, _) if ps.iter().any(|(n, _)| n == x) => t.clone(),
        Term::Lam(ps, b) => Term::Lam(ps.clone(), Box::new(renamed(b, x, s))),
        Term::Asc(b, d) => Term::Asc(Box::new(renamed(b, x, s)), d.clone()),
        Term::Embed(ns, b) => Term::Embed(ns.clone(), Box::new(renamed(b, x, s))),
        _ => t.clone(),
    }
}

pub fn chain(t: &Ty) -> (Vec<Ty>, Ty) {
    let mut ps = vec![];
    let mut cur = t;
    loop {
        match cur {
            Ty::K(n, a) if n == ARROW && a.len() == 2 => {
                ps.push(a[0].clone());
                cur = &a[1];
            }
            _ => return (ps, cur.clone()),
        }
    }
}

pub fn mk_chain(ps: &[Ty], r: Ty) -> Ty {
    let mut out = r;
    for p in ps.iter().rev() {
        out = Ty::K(ARROW.to_string(), vec![p.clone(), out]);
    }
    out
}

/// the same class, where the flexible class ⊥ (an unconstrained polymorphic constant, e.g. emptydict ∶ Dict α) equals anything
pub fn flex_eq(x: &Ty, y: &Ty) -> bool {
    if x == y || *x == Ty::F || *y == Ty::F {
        return true;
    }
    match (x, y) {
        (Ty::K(n, xs), Ty::K(m, ys)) => n == m && xs.len() == ys.len() && xs.iter().zip(ys.iter()).all(|(p, q)| flex_eq(p, q)),
        _ => false,
    }
}

pub fn has_var(t: &Ty) -> bool {
    match t {
        Ty::V(_) => true,
        Ty::K(_, a) => a.iter().any(has_var),
        Ty::F => false,
    }
}

/// substitute class variables; with flex, the unbound ones become the flexible class ⊥
fn subst(t: &Ty, s: &Subst, flex: bool) -> Ty {
    match t {
        Ty::V(n) => match s.get(n) {
            Some(r) => r.clone(),
            None => {
                if flex {
                    Ty::F
                } else {
                    t.clone()
                }
            }
        },
        Ty::K(n, a) => Ty::K(n.clone(), a.iter().map(|x| subst(x, s, flex)).collect()),
        Ty::F => Ty::F,
    }
}

fn comma_sep(xs: &[String]) -> String {
    xs.join(", ")
}

fn semi_sep(xs: &[String]) -> String {
    xs.join("; ")
}

/// the smallest class containing the value of a numeral written in base i-1
pub fn num_class(text: &str) -> Ty {
    let (bits, k) = match text.split_once('.') {
        None => (text.to_string(), 0usize),
        Some((a, b)) => (format!("{}{}", a, b), b.chars().count()),
    };
    let digits: Vec<u8> = bits.chars().rev().map(|c| if c == '1' { 1 } else { 0 }).collect();
    let z = val_digits(&digits);
    // den = b^k, n = |den|^2 = 2^k
    let mut den: GI = (Int::from_i64(1), Int::zero());
    for _ in 0..k {
        den = (den.0.add(&den.1).neg(), den.0.sub(&den.1));
    }
    let n = den.0.mul(&den.0).add(&den.1.mul(&den.1));
    let re_num = z.0.mul(&den.0).add(&z.1.mul(&den.1));
    let im_num = z.1.mul(&den.0).sub(&z.0.mul(&den.1));
    let divisible = |x: &Int| x.divrem(&n).1.is_zero();
    if im_num.is_zero() {
        if divisible(&re_num) {
            if !re_num.is_neg() {
                kk("ℕ")
            } else {
                kk("ℤ")
            }
        } else {
            kk("ℚ")
        }
    } else if divisible(&re_num) && divisible(&im_num) {
        kk("ℤ[i]")
    } else {
        kk("ℚ[i]")
    }
}

#[allow(dead_code)]
fn _keep(_: &Int) {}
