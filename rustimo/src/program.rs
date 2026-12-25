//! program.rs -- loader / driver for i-1 programs (counterpart of pymo/imo.py).
//!
//! A file is read in the notation chosen by its extension (x.bin.imo, x.hum.imo, x.imo = spec) or by section headers
//! (@bin  @spec  @hum on a line of their own).  Every section is translated to spec statements, the whole program is
//! checked by the class checker, and the definitions are run by the evaluator (lazy, call-by-need).
//!
//! A symbol that the program defines by  (sym "x")  is a FREE PARAMETER (docs/predicates.md §2): its class must be a number class, a
//! statement about it is simplified by lib/solve.imo, and its value cannot be demanded (Err::Demand).  A symbol defined by
//! (unknown "x")  is a placeholder: demanding it ends the run with  x unknown  (Err::Placeholder).
use crate::base::*;
use crate::core::*;
use crate::data;
use crate::hum::*;
use crate::layers::*;
use crate::quote::*;
use crate::syntax::*;
use crate::classes::*;
use std::collections::{BTreeSet, HashMap, HashSet, VecDeque};

/// stands for an ascribed name in the estimate of `free_of`
const SYMBOL: &str = "((sym …) in …)";
/// the 'files' of the statements the checker adds: the table of definitions, the symbols of embedded declarations
const QUOTE: &str = "<quote>";
const EMBED: &str = "<embed>";

pub struct Program {
    pub doc1: Doc1,
    pub doc2: Doc2,
    pub hum: Hum,
    /// file, statement, trusted
    pub statements: Vec<(String, Stmt, bool)>,
    pub checker: Checker,
    /// aligned with `statements` (None: the statement had an error)
    pub resolved: Vec<Option<Stmt>>,
    /// file, what, message
    pub errors: Vec<(String, String, String)>,
    /// defined symbol -> the notation of the section that defines it
    pub notation_of: HashMap<String, String>,
    /// set by an  @out bin|spec|hum  line
    pub out_mode: Option<String>,
    /// set by an  @system NAME  line: the file and the name of the axiomatic system in force
    pub system: Option<(String, String)>,
    /// the number of statements that came from the embedded prelude (they are first, and trusted)
    pub pre_count: usize,
    /// the definitions of the program itself, erased to de Bruijn terms (made by `check`)
    user_defs: Vec<(String, Core)>,
    /// every name that is defined (prelude and program), made by `check`
    defined: HashSet<String>,
    pub machine: Option<Machine>,
}

pub struct SourceFile {
    pub path: String,
    pub text: String,
}

/// the modules that implement the primitive operations of the calculus (docs/spec §10.1, §10.5): their functions are total, and an
/// application of one of them is a single step of a run
const PRIMITIVE_MODULES: [&str; 9] =
    ["logic.imo", "number.imo", "algebra.imo", "arith.imo", "text.imo", "code.imo", "verdict.imo", "class.imo", "prove.imo"];

fn base_file(path: &str) -> &str {
    path.rsplit('/').next().unwrap_or(path)
}

/// the names that  data T = K(…) | …  defines besides T:  K, is_K, K_1, …  (they stand in the record of T), with the name of the record
fn made_by_data(st: &Stmt, made: &mut HashMap<String, String>) {
    let args = |t: &Term, f: &str| match t {
        Term::App(g, xs) if **g == var(f) => Some(xs.clone()),
        _ => None,
    };
    if let Stmt::Def(record, _, body) = st {
        let mut rest = args(body, "dataᴷ").and_then(|xs| xs.last().cloned());
        while let Some(xs) = rest.as_ref().and_then(|t| args(t, "∷")) {
            if let Some([Term::Str(k), fields]) = args(&xs[0], "⊗").as_deref() {
                made.insert(k.clone(), record.clone());
                made.insert(format!("is_{}", k), record.clone());
                let (mut j, mut field) = (0, args(fields, "∷"));
                while let Some(ys) = field {
                    j += 1;
                    made.insert(format!("{}_{}", k, j), record.clone());
                    field = args(&ys[1], "∷");
                }
            }
            rest = xs.last().cloned();
        }
    }
}

impl Program {
    pub fn new() -> R<Program> {
        let d1 = Doc1::parse(data::DOC1)?;
        let d2 = Doc2::parse(data::DOC2)?.remap(&d1);
        let mut checker = Checker::new();
        checker.overloads = d2.overload_table();
        for e in &d2.entries {
            if e.role == "class" && e.rhs.len() == 1 {
                checker.class_names.insert(e.hum.clone(), e.rhs[0].clone());
            }
            if matches!(e.role.as_str(), "value" | "infixl" | "infixr" | "infix" | "prefix") {
                for x in &e.rhs {
                    checker.human.entry(x.clone()).or_insert_with(|| e.hum.clone()); // the first entry counts
                }
            }
        }
        Ok(Program {
            doc1: d1,
            hum: mk_hum(d2.clone()),
            doc2: d2,
            statements: vec![],
            checker,
            resolved: vec![],
            errors: vec![],
            notation_of: HashMap::new(),
            out_mode: None,
            system: None,
            pre_count: 0,
            user_defs: vec![],
            defined: HashSet::new(),
            machine: None,
        })
    }

    /// add the text of a file (or of a string) in the given default notation
    pub fn add_text(&mut self, text: &str, name: &str, trusted: bool, notation: &str) -> R<()> {
        if let Some(state) = last_state(text) {
            return self.add_state(state, name);
        }
        let mut out_mode = self.out_mode.clone();
        let mut lines: Vec<String> = vec![];
        for ln in text.split('\n') {
            let words: Vec<&str> = ln.split_whitespace().collect();
            if words.len() == 2 && words[0] == "@notation" {
                // docs/spec, section 18.3, M3
                match words[1] {
                    "1" => return parse_err(format!("{} is written for the notation 1, in which != is the inequality; now /= is the inequality and != compares the codes: write /= for !=, then say @notation 2", name)),
                    "2" => lines.push(String::new()),
                    w => return parse_err(format!("{}: @notation takes 1 or 2, not {}", name, w)),
                }
                continue;
            }
            if words.len() == 2 && words[0] == "@out" {
                let w = words[1];
                if w == "bin" || w == "spec" || w == "hum" {
                    out_mode = Some(w.to_string());
                    lines.push(String::new());
                    continue;
                }
                return parse_err(format!("{}: @out takes bin, spec or hum, not {}", name, w));
            }
            if words.len() == 2 && words[0] == "@system" {
                if let Some((_, other)) = &self.system {
                    return parse_err(format!("{}: a program installs at most one system: {} is in force", name, other));
                }
                self.system = Some((name.to_string(), words[1].to_string()));
                lines.push(String::new());
                continue;
            }
            lines.push(ln.to_string());
        }
        let text2 = lines.join("\n");
        self.out_mode = out_mode;
        for (mode, chunk) in split_sections(&text2, notation) {
            let sts = match mode.as_str() {
                "spec" => parse_statements(&chunk)?,
                "bin" => parse_statements(&bin_to_spec_text(&chunk, &self.doc1)?)?,
                _ => hum_statements(&self.hum, &chunk)?,
            };
            if !trusted {
                for st in &sts {
                    if let Stmt::Def(n, _, _) = st {
                        self.notation_of.insert(n.clone(), mode.clone());
                    }
                }
            }
            for st in sts {
                self.statements.push((name.to_string(), st, trusted));
            }
        }
        Ok(())
    }

    /// a state of a trace (docs/spec Definition 10.12): a program of the core calculus, which is not class-checked again
    fn add_state(&mut self, state: &str, name: &str) -> R<()> {
        let (text, symbols) = state.split_once("\n@symbols").unwrap_or((state, ""));
        for l in symbols.lines() {
            if let Some((a, b)) = l.split_once(" := ") {
                self.doc1.add_local(a, b);
                self.doc1.local.push((a.to_string(), b.to_string()));
            }
        }
        let mut lines = vec![];
        for l in text.lines() {
            match l.strip_prefix("@out ") {
                Some(m) => self.out_mode = Some(m.to_string()),
                None => lines.push(l),
            }
        }
        for st in parse_statements(&bin_to_spec_text(&lines.join("\n"), &self.doc1)?)? {
            self.statements.push((name.to_string(), st, false));
        }
        self.checker.unchecked = true;
        Ok(())
    }

    /// add a file; a bin program brings its local symbol table (x.sbl next to x.bin.imo)
    pub fn add_file(&mut self, f: &SourceFile, trusted: bool) -> R<()> {
        let path = &f.path;
        let before = match path.rfind(".imo") {
            Some(k) => &path[..k],
            None => path.as_str(),
        };
        let local = format!("{}.sbl", before.replace(".bin", "").replace(".hum", "").replace(".spec", ""));
        let uses_bin = default_notation(path) == "bin" || format!("\n{}", f.text).contains("\n@bin");
        if uses_bin && std::path::Path::new(&local).is_file() {
            let tbl = read_utf8(&local).map_err(|e| Err::Parse(format!("{}: {}", local, e)))?;
            for line in tbl.split('\n') {
                if line.contains(" := ") && !line.starts_with('⍝') {
                    let parts: Vec<&str> = line.split(" := ").collect();
                    if parts.len() != 2 {
                        return parse_err(format!("bad line in {}", basename(&local)));
                    }
                    let a = strip(parts[0]);
                    let b = strip(parts[1]);
                    if self.doc1.s2b.contains_key(a) {
                        continue;
                    }
                    if let Some(other) = self.doc1.b2s.get(b) {
                        return parse_err(format!(
                            "{}: local code {} for {} is already doc 1's code for {} (doc 1 grew: regenerate the local table with  i1.py translate … --to bin)",
                            basename(&local),
                            b,
                            a,
                            other
                        ));
                    }
                    self.doc1.add_local(a, b);
                }
            }
        }
        self.add_text(&f.text, path, trusted, default_notation(path))
    }

    // ------------------------------------------------------------ checking
    /// a main of the class Cls(C) that contains a symbol is printed as its set term (docs/spec Definition 13.3): for a class C that is not a
    /// number class its value is the code of this term
    fn set_main(&mut self) {
        let element = match self.checker.sigs.get("main").and_then(|v| v.first()).map(|c| self.checker.norm(c)) {
            Some(Ty::K(n, a)) if n == "Dset" && a.len() == 1 && self.checker.datum(&a[0]) => a[0].clone(),
            _ => return,
        };
        let open = |r: &Option<Stmt>| matches!(r, Some(Stmt::Def(n, ps, b)) if n == "main" && ps.is_empty() && self.checker.symbolic(&vec![], b, &[]));
        if !self.resolved.iter().any(open) {
            return;
        }
        let coded = Ty::K(CODED.to_string(), vec![element]);
        for r in self.resolved.iter_mut() {
            match r {
                Some(Stmt::Def(n, ps, b)) if n == "main" && ps.is_empty() => {
                    *b = app(CODED, vec![b.clone()]);
                }
                Some(Stmt::Decl(n, c)) if n == "main" => *c = coded.clone(),
                _ => {}
            }
        }
        self.checker.sigs.insert("main".to_string(), vec![coded]);
    }

    /// a main of the class Verdict that contains a symbol or a quantifier has the class Prop (docs/spec Definition 13.3)
    fn statement_main(&mut self) {
        self.set_main();
        let verdict = self.checker.sigs.get("main").and_then(|v| v.first()).map_or(false, |c| self.checker.norm(c) == kk("Verdict"));
        let at = self.resolved.iter().position(|r| matches!(r, Some(Stmt::Def(n, _, _)) if n == "main"));
        if let (true, Some(i)) = (verdict, at) {
            let new = match &self.resolved[i] {
                Some(Stmt::Def(_, ps, b)) if ps.is_empty() => applied_to(b, "truthⱽ").filter(|t| self.checker.is_open(t)).cloned(),
                _ => None,
            };
            if let Some(t) = new {
                self.resolved[i] = Some(Stmt::Def("main".to_string(), vec![], t));
                for r in self.resolved.iter_mut() {
                    if let Some(Stmt::Decl(n, c)) = r {
                        if n == "main" {
                            *c = kk("Ω");
                        }
                    }
                }
                self.checker.sigs.insert("main".to_string(), vec![kk("Ω")]);
            }
        }
    }

    /// main demands the specifications of the definitions that it uses
    fn specified_main(&mut self, duties: &[(String, String, String)]) {
        if duties.is_empty() {
            return;
        }
        let bodies: HashMap<&String, &Term> = self.resolved.iter().filter_map(|r| if let Some(Stmt::Def(n, _, b)) = r { Some((n, b)) } else { None }).collect();
        let mut seen: HashSet<String> = HashSet::new();
        let mut todo = vec!["main".to_string()];
        while let Some(n) = todo.pop() {
            if let (Some(b), false) = (bodies.get(&n), seen.contains(&n)) {
                let mut used = HashSet::new();
                names_in(b, &mut used);
                todo.extend(used);
            }
            seen.insert(n);
        }
        for r in self.resolved.iter_mut() {
            if let Some(Stmt::Def(n, ps, b)) = r {
                if n == "main" && ps.is_empty() {
                    for (_, text, name) in duties.iter().filter(|(d, _, _)| seen.contains(d)) {
                        *b = app("specᴷ", vec![Term::Str(text.clone()), app("truthⱽ", vec![var(name)]), b.clone()]);
                    }
                }
            }
        }
    }

    /// check the program: class errors are collected in `errors`; the statements that mention a relation on ℝ[i] or a free parameter are
    /// then written as codes (quote.rs)
    pub fn check(&mut self) -> R<()> {
        self.statements.retain(|(f, _, _)| f != QUOTE && f != EMBED);
        Program::free_of(&mut self.checker, &self.statements);
        let n = self.statements.len();
        let mut resolved: Vec<Option<Stmt>> = Vec::with_capacity(n);
        let mut added: Vec<(usize, Stmt)> = vec![]; // the statements that declare the symbols x‹D›, and where they go
        let mut errors: Vec<(String, String, String)> = vec![];
        let mut made: HashMap<String, String> = HashMap::new(); // the functions that a class declaration makes, with the record of the class
        let mut duties: Vec<(String, String, String)> = vec![]; // the specifications: the definition with it, its message, the name of its statement
        for i in 0..n {
            if i == self.pre_count {
                if let Err(e) = self.install() {
                    errors.push(e);
                }
            }
            if i >= self.pre_count {
                made_by_data(&self.statements[i].1, &mut made);
            }
            let r = {
                let (_, st, trusted) = &self.statements[i];
                self.checker.check_statement(st, *trusted)?
            };
            // the symbols of its embedded declarations are declared in front of it
            for (s, d) in std::mem::take(&mut self.checker.embedded) {
                let def = Stmt::Def(s.clone(), vec![], app("sym", vec![Term::Str(base_name(&s).to_string())]));
                added.push((i, Stmt::Decl(s, d)));
                added.push((i, def));
            }
            // the statement that the domain of a specification is inside the declared one
            for (text, holds) in std::mem::take(&mut self.checker.duties) {
                let name = format!("⊆‹{}›", duties.len() + 1);
                let (decl, def) = (Stmt::Decl(name.clone(), kk("Ω")), Stmt::Def(name.clone(), vec![], holds));
                let _ = self.checker.check_statement(&decl, false)?;
                match self.checker.check_statement(&def, false)? {
                    Ok(new) => {
                        for (s, d) in std::mem::take(&mut self.checker.embedded) {
                            let sym = Stmt::Def(s.clone(), vec![], app("sym", vec![Term::Str(base_name(&s).to_string())]));
                            added.push((i, Stmt::Decl(s, d)));
                            added.push((i, sym));
                        }
                        added.push((i, decl));
                        added.push((i, new.unwrap_or(def)));
                        if let Stmt::Def(n, _, _) = &self.statements[i].1 {
                            duties.push((n.clone(), text, name));
                        }
                    }
                    Err(e) => errors.push((self.statements[i].0.clone(), "domain".to_string(), e)),
                }
            }
            match r {
                Ok(Some(new)) => resolved.push(Some(new)),
                Ok(None) => {
                    // as written: a statement of the prelude moves to `resolved`, the others are copied (they are small)
                    if self.statements[i].2 {
                        resolved.push(Some(std::mem::replace(&mut self.statements[i].1, Stmt::Fact(Term::Num(String::new())))));
                    } else {
                        resolved.push(Some(self.statements[i].1.clone()));
                    }
                }
                Err(e) => {
                    let st = &self.statements[i].1;
                    let what = match st {
                        Stmt::Def(n, _, _) => n.clone(),
                        Stmt::Decl(n, _) => n.clone(),
                        _ => pp_statement(st),
                    };
                    let error = (self.statements[i].0.clone(), made.get(&what).cloned().unwrap_or(what), e);
                    if !errors.contains(&error) {
                        errors.push(error); // (one mistake in a class declaration is one error, not one for each function that it makes)
                    }
                    resolved.push(None);
                }
            }
        }
        for (i, st) in added.into_iter().rev() {
            self.statements.insert(i, (EMBED.to_string(), st.clone(), false));
            resolved.insert(i, Some(st));
        }
        // the free parameters in declaration order
        let mut at: HashMap<&str, usize> = HashMap::new();
        for (i, (_, st, _)) in self.statements.iter().enumerate() {
            if let Stmt::Decl(n, _) = st {
                at.entry(n.as_str()).or_insert(i);
            }
        }
        self.checker.free.sort_by_key(|(n, _)| at.get(n.as_str()).copied().unwrap_or(usize::MAX));
        let mut defs_for_taint: Vec<(String, Vec<String>, Term)> = vec![];
        for ((_, _, t), r) in self.statements.iter().zip(resolved.iter()) {
            if let (false, Some(Stmt::Def(n, ps, b))) = (*t, r) {
                defs_for_taint.push((n.clone(), ps.clone(), b.clone()));
            }
        }
        self.checker.settle_taint(&defs_for_taint);
        self.resolved = resolved;
        self.statement_main();
        self.errors = errors;
        if self.errors.is_empty() && !self.checker.unchecked {
            self.ground_main();
        }
        if !self.errors.is_empty() {
            return Ok(());
        }
        self.specified_main(&duties);
        self.codes_of()?;
        let translated = self.checker.sigs.contains_key(ENV_NAME); // (it has its table already)
        let own = |i: usize| !translated && matches!(self.statements.get(i), Some((_, _, false)));
        let states = |(i, r): (usize, &Option<Stmt>)| matches!(r, Some(Stmt::Def(_, _, b)) if has_quote(b) || (own(i) && has_verdict(b)));
        if !self.checker.unchecked && self.resolved.iter().enumerate().any(states) {
            self.quote_program()?;
        }
        // the definitions of the program, in de Bruijn form (those of the embedded prelude are erased when they are first needed)
        self.defined = HashSet::new();
        self.user_defs = vec![];
        for (i, r) in self.resolved.iter().enumerate() {
            if let Some(Stmt::Def(n, ps, b)) = r {
                self.defined.insert(n.clone());
                if i >= self.pre_count && !self.checker.is_free(n) {
                    self.user_defs.push(erase_def(n, ps, b)?);
                }
            }
        }
        Ok(())
    }

    /// the system of the  @system  line: a constant of the class System or FormalSystem, of the program or of the library
    fn install(&mut self) -> Result<(), (String, String, String)> {
        let (file, name) = match &self.system {
            Some(x) => x.clone(),
            None => return Ok(()),
        };
        let spec = self.checker.overloads.get(&name).and_then(|v| v.first().cloned()).unwrap_or_else(|| name.clone());
        let declared = |n: &str| {
            self.statements.iter().find_map(|(_, s, t)| match (s, *t) {
                (Stmt::Decl(m, ty), false) if m == n => Some(ty.clone()),
                _ => None,
            })
        };
        let class = declared(&name).map(|c| (name.clone(), c)).or_else(|| self.checker.sigs.get(&spec).and_then(|v| v.first()).map(|c| (spec.clone(), c.clone())));
        match class {
            Some((n, c)) if c == kk("System") || c == kk("FormalSystem") => {
                self.checker.install(&n, c == kk("FormalSystem"));
                self.system = Some((file, n));
                Ok(())
            }
            Some((_, c)) => Err((file, "@system".to_string(), format!("{} has the class {}, not System or FormalSystem", name, show_type(&c)))),
            None => Err((file, "@system".to_string(), format!("undeclared symbol {}", name))),
        }
    }

    /// a system is registered before the program runs: what is wrong with it is a static error (docs/spec Proposition 10.17(ii))
    pub fn register(&mut self) -> R<()> {
        if let Some((file, name)) = self.system.clone() {
            let v = self.val(&name)?;
            match self.machine().whnf(&v) {
                Err(Err::Refused(m)) => self.errors.push((file, name, m)),
                r => {
                    r?;
                }
            }
            self.machine().take_unsure();
        }
        Ok(())
    }

    /// before checking: what the program defines, which of its names are free parameters (defined by sym, of a class other than Param),
    /// which it declares and never defines, and a first estimate of which definitions need the value of a free parameter
    fn free_of(c: &mut Checker, stmts: &[(String, Stmt, bool)]) {
        let defined: HashSet<&str> = stmts
            .iter()
            .filter_map(|(_, s, _)| match s {
                Stmt::Def(n, _, _) => Some(n.as_str()),
                _ => None,
            })
            .collect();
        let mut classes: Vec<(&String, &Ty)> = vec![]; // in declaration order
        let mut declared: HashMap<&str, &Ty> = HashMap::new();
        c.undefined = HashSet::new();
        for (_, s, trusted) in stmts {
            if let (Stmt::Decl(n, ty), false) = (s, *trusted) {
                if declared.insert(n.as_str(), ty).is_none() {
                    classes.push((n, ty));
                }
                if !defined.contains(n.as_str()) && !is_class_or_stmt(ty) {
                    c.undefined.insert(n.clone());
                }
            }
        }
        for (n, ty) in &classes {
            declared.insert(n.as_str(), ty); // the first declaration of a name counts
        }
        let user: Vec<(&String, &Vec<String>, &Term)> = stmts
            .iter()
            .filter_map(|(_, s, t)| match (s, *t) {
                (Stmt::Def(n, ps, b), false) => Some((n, ps, b)),
                _ => None,
            })
            .collect();
        c.program = HashMap::new();
        for (n, _, _) in &user {
            if let Some(ty) = declared.get(n.as_str()) {
                c.program.entry((*n).clone()).or_insert_with(|| ((*ty).clone(), 0)).1 += 1;
            }
        }
        for (_, s, trusted) in stmts {
            if let (Stmt::Def(n, _, _), true) = (s, *trusted) {
                if let Some(e) = c.program.get_mut(n) {
                    e.1 += 1; // (the definition of a library name counts: the program's is then its second)
                }
            }
        }
        let by_sym: HashSet<&str> = user.iter().filter(|(_, _, b)| applied_to(b, "sym").is_some()).map(|(n, _, _)| n.as_str()).collect();
        c.free = classes.iter().filter(|(n, ty)| by_sym.contains(n.as_str()) && **ty != kk("Param")).map(|(n, _)| ((*n).clone(), None)).collect();
        let mut uses: HashMap<String, HashSet<String>> = HashMap::new();
        for (n, ps, b) in &user {
            let bound: HashSet<String> = ps.iter().cloned().collect();
            uses.insert((*n).clone(), refs(b, &bound, &c.overloads));
        }
        let mut tainted: HashSet<String> = c.free.iter().map(|(n, _)| n.clone()).collect();
        tainted.insert(SYMBOL.to_string());
        loop {
            let new: Vec<String> = uses.iter().filter(|(n, u)| !tainted.contains(*n) && u.iter().any(|x| tainted.contains(x))).map(|(n, _)| n.clone()).collect();
            if new.is_empty() {
                break;
            }
            tainted.extend(new);
        }
        c.raw_taint = tainted.into_iter().filter(|n| !c.free.iter().any(|(m, _)| m == n)).collect();
        c.taint = HashMap::new();
    }

    /// main is evaluated, so its value may not need that of a free parameter (docs/spec, Definition 13.3): a main about one is a
    /// statement.  The error names the first free parameter that its value needs.
    fn ground_main(&mut self) {
        let c = &self.checker;
        if !c.taint.get("main").copied().unwrap_or(false) {
            return;
        }
        let mut defs: HashMap<&str, (&Vec<String>, &Term)> = HashMap::new();
        for ((_, _, t), r) in self.statements.iter().zip(self.resolved.iter()) {
            if let (false, Some(Stmt::Def(n, ps, b))) = (*t, r) {
                if applied_to(b, CODED).is_some() && n == "main" {
                    return; // a set term is printed as it stands
                }
                defs.insert(n.as_str(), (ps, b));
            }
        }
        let scope = |ps: &Vec<String>| ps.iter().cloned().collect::<HashSet<String>>();
        let mut seen: HashSet<&str> = HashSet::new();
        let mut todo: VecDeque<(&Term, HashSet<String>)> = VecDeque::new();
        if let Some((ps, b)) = defs.get("main") {
            todo.push_back((b, scope(ps)));
        }
        let mut found = "";
        while let Some((t, bound)) = todo.pop_front() {
            match t {
                Term::Var(n) if !bound.contains(n) && seen.insert(n) => {
                    if c.is_free(n) {
                        found = n;
                        break;
                    }
                    if let (Some(true), Some((ps, b))) = (c.taint.get(n).copied(), defs.get(n.as_str())) {
                        todo.push_back((b, scope(ps)));
                    }
                }
                Term::App(f, args) => {
                    todo.push_back((f, bound.clone()));
                    todo.extend(args.iter().map(|a| (a, bound.clone())));
                }
                Term::Lam(ps, b) => {
                    let mut bd = bound;
                    bd.extend(ps.iter().map(|(n, _)| n.clone()));
                    todo.push_back((b, bd));
                }
                _ => {}
            }
        }
        let file = self.statements.iter().find(|(_, s, t)| !*t && matches!(s, Stmt::Def(n, _, _) if n == "main")).map_or(String::new(), |x| x.0.clone());
        let e = format!(
            "its value needs the free parameter {}, which has no value: a main about a free parameter is a statement (class Prop), not a {}",
            c.hum_name(found),
            c.sigs.get("main").and_then(|v| v.first()).map_or(String::new(), show_type)
        );
        self.errors.push((file, "main".to_string(), e));
    }

    /// program-local codes (doc 1 format) for the program's own symbols, assigned when the program is checked and in a fixed order
    fn codes_of(&mut self) -> R<()> {
        let mut order: Vec<String> = self.checker.free.iter().map(|(n, _)| n.clone()).collect();
        for (_, s, trusted) in &self.statements {
            if let (Stmt::Decl(n, _), false) = (s, *trusted) {
                if n != ENV_NAME && self.checker.sigs.contains_key(n) {
                    order.push(n.clone());
                }
            }
        }
        for n in order {
            self.doc1.code(&n, true)?;
        }
        let table = self.resolved.iter().find_map(|r| match r {
            Some(Stmt::Def(n, _, b)) if n == ENV_NAME => Some(b.clone()),
            _ => None,
        });
        if let Some(t) = table {
            self.function_rows(&t);
        }
        Ok(())
    }

    /// the names of the functions in the table of a translated program: a row (code, nat_gd … f …) is that of f at one class
    fn function_rows(&mut self, table: &Term) {
        let mut t = table;
        while let Term::App(cons, items) = t {
            if **cons != var("∷") || items.len() != 2 {
                return;
            }
            t = &items[1];
            let (code, row) = match &items[0] {
                Term::App(_, p) if p.len() == 2 => (&p[0], &p[1]),
                _ => continue,
            };
            let (code, row) = match (code, row) {
                (Term::App(_, c), Term::App(h, r)) if **h == var("nat_gd") && r.len() == 4 => (&c[0], &r[2]),
                _ => continue,
            };
            let (f, classes) = match row {
                Term::Lam(ps, b) => match &**b {
                    Term::App(f, _) => (&**f, ps.iter().map(|p| p.1.clone()).collect()),
                    _ => continue,
                },
                f => (f, vec![]),
            };
            if let (Term::Num(b), Term::Var(f)) = (code, f) {
                let name = self.doc1.name_code(b, f);
                if !classes.is_empty() {
                    self.checker.taken.insert(name, classes);
                }
            }
        }
    }

    /// replace every statement φ by  simplify′ ε⌜⌝ ⌜φ⌝  and add the table of definitions
    fn quote_program(&mut self) -> R<()> {
        let (qrs, tab, doc2, taken) = {
            let sts: Vec<(bool, Option<&Stmt>)> = self.statements.iter().map(|(_, _, t)| *t).zip(self.resolved.iter().map(|r| r.as_ref())).collect();
            let (qr, d1) = mk_quoter(&self.checker, &sts, &self.doc1)?;
            let mut st = QS { doc: d1, needed: vec![], natives: HashMap::new(), taken: HashMap::new(), made: 0 };
            let mut replaced: Vec<(usize, Stmt)> = vec![];
            for (i, r) in self.resolved.iter().enumerate() {
                if let Some(Stmt::Def(n, ps, b)) = r {
                    let own = !matches!(self.statements.get(i), Some((_, _, true)));
                    let b = &if own { qr.at_closed_arguments(ps, b) } else { b.clone() };
                    if has_quote(b) || (own && has_verdict(b)) {
                        // the classes of the parameters
                        let classes = self.checker.sigs.get(n).filter(|v| v.len() == 1).map_or(vec![], |v| chain(&v[0]).0);
                        let mut loc: Loc = vec![];
                        for (i, p) in ps.iter().enumerate() {
                            loc_insert(&mut loc, p, classes.get(i).cloned().unwrap_or(Ty::F));
                        }
                        let b2 = qr.quote_replace(&mut st, b, &loc)?;
                        replaced.push((i, Stmt::Def(n.clone(), ps.clone(), b2)));
                    }
                }
            }
            let tab = qr.quote_table(&mut st)?;
            (replaced, tab, st.doc, st.taken)
        };
        for (i, st) in qrs {
            self.resolved[i] = Some(st);
        }
        self.doc1 = doc2;
        self.checker.taken.extend(taken);
        let env_ty = Ty::K("𝔏".to_string(), vec![Ty::K("𝔓".to_string(), vec![kk("𝔇"), kk("𝔔")])]);
        if let Err(e) = self.checker.declare(ENV_NAME, &env_ty) {
            return Err(Err::Eval(format!("quote: ε⌜⌝ declaration: {}", e)));
        }
        let at = self.statements.iter().take_while(|(_, _, t)| *t).count();
        let decl_st = Stmt::Decl(ENV_NAME.to_string(), env_ty);
        let def_st = Stmt::Def(ENV_NAME.to_string(), vec![], tab);
        self.statements.insert(at, (QUOTE.to_string(), def_st.clone(), false));
        self.statements.insert(at, (QUOTE.to_string(), decl_st.clone(), false));
        self.resolved.insert(at, Some(def_st));
        self.resolved.insert(at, Some(decl_st));
        Ok(())
    }

    // ------------------------------------------------------------ building
    pub fn user_statements(&self) -> Vec<Stmt> {
        self.statements
            .iter()
            .zip(self.resolved.iter())
            .filter_map(|((_, _, t), r)| if *t { None } else { r.clone() })
            .collect()
    }

    /// the statements of the program as they are written in the spec and the binary notation, and the symbol table: there a name has no
    /// digits, so z1 is z₁
    pub fn spelled(&self) -> (Vec<Stmt>, Doc1, HashMap<String, String>) {
        let mut names: HashMap<String, String> = HashMap::new();
        let digits = |n: &str| n.chars().any(|c| c.is_ascii_digit());
        let sts = self.user_statements();
        for s in &sts {
            match s {
                Stmt::Decl(n, _) if digits(n) => {
                    names.insert(n.clone(), undigit(n));
                }
                Stmt::Def(_, ps, b) => {
                    names.extend(ps.iter().filter(|p| digits(p)).map(|p| (p.clone(), undigit(p))));
                    binders(b, &mut |p| {
                        if digits(p) {
                            names.insert(p.to_string(), undigit(p));
                        }
                    });
                }
                _ => {}
            }
        }
        let mut doc = self.doc1.clone();
        doc.rename(&names);
        (sts.iter().map(|s| rename_stmt(s, &names)).collect(), doc, names)
    }

    pub fn spec_text(&self) -> String {
        self.spelled().0.iter().map(|s| format!("{}\n", pp_statement(s))).collect()
    }

    pub fn bin_text(&mut self) -> R<String> {
        let (sts, doc, _) = self.spelled();
        self.doc1 = doc;
        spec_statements_to_bin_text(&sts, &mut self.doc1, true)
    }

    pub fn local_table(&self) -> String {
        self.doc1.render(&["program-local symbols (same format as doc 1)"])
    }

    /// the human name of a spec symbol (reverse doc 2; a symbol of the program is its own name, and x‹D› is x)
    pub fn hum_name(&self, spec: &str) -> String {
        self.checker.hum_name(spec).to_string()
    }

    /// build the evaluator (Rustimo compiles a definition when it is first needed, Compimo compiles what `roots` and the program use)
    pub fn build(&mut self, roots: &[String]) -> R<()> {
        let mut defs: Vec<(String, Source)> = Vec::with_capacity(self.resolved.len());
        for ((module, _, _), r) in self.statements.iter().zip(self.resolved.iter_mut()).take(self.pre_count) {
            if let Some(Stmt::Def(n, ps, b)) = r.take() {
                let primitive = PRIMITIVE_MODULES.contains(&base_file(module));
                defs.push((n, if primitive { Source::Primitive(ps, b) } else { Source::Term(ps, b) }));
            }
        }
        for (n, c) in std::mem::take(&mut self.user_defs) {
            defs.push((n, Source::Core(c)));
        }
        let mut extra: Vec<(String, Err)> = vec![];
        for (n, _) in &self.checker.free {
            let h = self.hum_name(n);
            let msg = format!(
                "{} is a free parameter, so it has no value; use it in a statement — a relation such as {} == 1 — which is simplified, not evaluated",
                h, h
            );
            extra.push((n.clone(), Err::Demand(msg)));
        }
        // the placeholders of the program: every (unknown "x") is a global of its own (syntax::erase), whose value is the error  x unknown
        for n in self.checker.program.keys() {
            let x = self.hum_name(n);
            for l in [n.as_str(), x.as_str(), base_name(n)].into_iter().collect::<BTreeSet<&str>>() {
                extra.push((format!("{}{}", UNKNOWN, l), Err::Placeholder(format!("{} unknown", l))));
            }
        }
        self.machine = Some(Machine::build(defs, extra, roots)?);
        Ok(())
    }

    /// the globals that some definition of the program uses and nothing defines (checked programs only)
    pub fn missing(&mut self) -> R<Vec<String>> {
        if !self.errors.is_empty() {
            return Ok(vec![]);
        }
        let mut defined: HashSet<&str> = self.defined.iter().map(|n| n.as_str()).collect();
        for (n, _) in &self.checker.free {
            defined.insert(n.as_str());
        }
        let mut missing: BTreeSet<String> = BTreeSet::new();
        for (_, c) in &self.user_defs {
            collect_missing(c, &defined, &mut missing);
        }
        Ok(missing.into_iter().collect())
    }

    pub fn machine(&self) -> &Machine {
        self.machine.as_ref().expect("the program is not built")
    }

    pub fn val(&self, n: &str) -> R<V> {
        self.machine().global(n)
    }
}

fn collect_missing(c: &Core, defined: &HashSet<&str>, out: &mut BTreeSet<String>) {
    // iterative over the spine of applications to keep the native stack shallow for long numerals
    let mut stack: Vec<&Core> = vec![c];
    while let Some(c) = stack.pop() {
        match c {
            Core::G(g) => {
                if !defined.contains(g.as_str()) && !g.starts_with(UNKNOWN) {
                    out.insert(g.clone());
                }
            }
            Core::L(b) => stack.push(b),
            Core::A(f, x) => {
                stack.push(x);
                stack.push(f);
            }
            Core::V(_) => {}
        }
    }
}

fn is_class_or_stmt(ty: &Ty) -> bool {
    let mut cur = ty;
    loop {
        match cur {
            Ty::K(n, a) if n == "→" && a.len() == 2 => cur = &a[1],
            _ => break,
        }
    }
    *cur == kk("𝒦") || *cur == kk("𝒮")
}

fn refs(t: &Term, bound: &HashSet<String>, overloads: &std::collections::BTreeMap<String, Vec<String>>) -> HashSet<String> {
    match t {
        Term::Var(n) => {
            if bound.contains(n) {
                HashSet::new()
            } else {
                match overloads.get(n) {
                    Some(v) => v.iter().cloned().collect(),
                    None => std::iter::once(n.clone()).collect(),
                }
            }
        }
        Term::App(f, args) => {
            let mut s = refs(f, bound, overloads);
            for a in args {
                s.extend(refs(a, bound, overloads));
            }
            s
        }
        Term::Lam(ps, b) => {
            let mut bd = bound.clone();
            for (n, _) in ps {
                bd.insert(n.clone());
            }
            refs(b, &bd, overloads)
        }
        Term::Asc(e, ty) => {
            let mut s = refs(e, bound, overloads);
            if applied_to(e, "sym").is_some() && *ty != kk("Param") {
                s.insert(SYMBOL.to_string());
            }
            s
        }
        Term::Embed(names, b) => {
            let mut bd = bound.clone();
            bd.extend(names.iter().map(|(n, _)| n.clone()));
            refs(b, &bd, overloads)
        }
        _ => HashSet::new(),
    }
}

/// the names that the lambdas of a term bind
fn binders(t: &Term, f: &mut dyn FnMut(&str)) {
    match t {
        Term::App(g, args) => {
            binders(g, f);
            args.iter().for_each(|a| binders(a, f));
        }
        Term::Lam(ps, b) => {
            ps.iter().for_each(|(p, _)| f(p));
            binders(b, f);
        }
        _ => {}
    }
}

/// the last complete state of a trace, if the text is a trace
fn last_state(text: &str) -> Option<&str> {
    if !text.starts_with("@state ") {
        return None;
    }
    let end = text.rfind("\n@end")?;
    let start = text[..end].rfind("@state ")?;
    text[start..end].split_once('\n').map(|x| x.1)
}

/// load the prelude and the files and check them
pub fn load_program(files: &[SourceFile], trusted_paths: &[String], with_prelude: bool) -> R<Program> {
    let mut p = Program::new()?;
    if with_prelude {
        // I1_SKIP_LIB=a.imo,b.imo leaves the named library files out (libsrc/build.sh translates a module that is itself part of the prelude)
        let skip: Vec<String> = std::env::var("I1_SKIP_LIB").map(|v| v.split(',').map(|x| x.trim().to_string()).collect()).unwrap_or_default();
        for (path, text) in data::lib_files() {
            if skip.iter().any(|x| !x.is_empty() && path.ends_with(x.as_str())) {
                continue;
            }
            p.add_file(&SourceFile { path: path.to_string(), text: text.to_string() }, true)?;
        }
        p.pre_count = p.statements.len();
    }
    for f in files {
        let trusted = trusted_paths.contains(&f.path);
        p.add_file(f, trusted)?;
    }
    p.check()?;
    Ok(p)
}
