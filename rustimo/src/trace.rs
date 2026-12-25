//! trace.rs -- the trace of a run (docs/spec §10.4, Definition 10.12): states of the standard run, each one a program in the binary
//! notation.  A state is read back from the graph of the machine when a step begins: the expression under evaluation in the middle of
//! what is waiting for it (the stack), and one definition for each shared node.  States are written after 0, 1, 2, 4, 8, … steps, when
//! the run is halted, and at its end.
//!
//! What stays by its name: the constants of the library, evaluated or not (they are the standard environment, Axiom A22).
use super::*;
use crate::layers::spec_statements_to_bin_text;
use crate::program::*;
use crate::syntax::{var, Stmt};
use crate::classes::rename_stmt;
use std::collections::HashSet;

/// the state of the tracing of one run
pub struct Tracer {
    /// the names of the globals, by the address of their node, and whether the program (not the library) defines them
    names: HashMap<*const Thunk, (String, bool)>,
    /// the primitives that evaluate their argument themselves: the height of the stack when they began
    pub hosts: Vec<(usize, Host, V)>,
    /// steps made, and the number of steps at which the next state is written
    pub done: u64,
    pub next: u64,
    /// the step bound of the run
    pub bound: u64,
    write: Box<dyn FnMut(u64, Vec<Stmt>)>,
}

/// the fuel up to the next state or the step bound
impl Tracer {
    pub fn portion(&mut self) -> u64 {
        let k = self.next.min(self.bound) - self.done;
        self.done += k;
        k
    }
}

struct Reader<'a> {
    names: &'a HashMap<*const Thunk, (String, bool)>,
    prims: &'a [(V, &'static str)],
    given: HashMap<*const Thunk, String>,
    todo: Vec<(String, V)>,
    /// the nodes under evaluation: their definitions come from the stack
    running: HashMap<*const Thunk, Term>,
    bound: usize,
}

/// a, b, …, z, ba, bb, … : a name without digits
fn letters(mut k: usize) -> String {
    let mut s = vec![];
    loop {
        s.push((b'a' + (k % 26) as u8) as char);
        k /= 26;
        if k == 0 {
            break;
        }
    }
    s.iter().rev().collect()
}

fn apply(f: Term, args: Vec<Term>) -> Term {
    if args.is_empty() {
        return f;
    }
    match f {
        Term::App(g, mut held) => {
            held.extend(args);
            Term::App(g, held)
        }
        _ => Term::App(Box::new(f), args),
    }
}

impl<'a> Reader<'a> {
    /// the name of a node; a node without one gets a name and a definition of its own
    fn node(&mut self, v: &V) -> Term {
        let p = Rc::as_ptr(v);
        if let Some((n, _)) = self.names.get(&p) {
            if !self.running.contains_key(&p) {
                return var(n);
            }
        }
        if let Some((_, n)) = self.prims.iter().find(|(q, _)| Rc::ptr_eq(q, v)) {
            return var(n);
        }
        if let St::Done(Val::Fun(f)) = v.state() {
            if !Rc::ptr_eq(f, v) {
                return self.node(&f.clone());
            }
        }
        if let Some(n) = self.given.get(&p) {
            return var(n);
        }
        let n = format!("s‹{}›", letters(self.given.len()));
        self.given.insert(p, n.clone());
        self.todo.push((n.clone(), v.clone()));
        var(&n)
    }

    fn frame(&mut self, vs: &[V]) -> Vec<Term> {
        vs.iter().map(|v| self.node(v)).collect()
    }

    fn lambda(&mut self, info: &LamInfo, mut env: Vec<Term>) -> Term {
        let ps: Vec<String> = (0..info.arity)
            .map(|_| {
                self.bound += 1;
                format!("v‹{}›", letters(self.bound - 1))
            })
            .collect();
        env.extend(ps.iter().map(|p| var(p)));
        let body = self.code(&info.body, &env);
        Term::Lam(ps.into_iter().map(|p| (p, None)).collect(), Box::new(body))
    }

    fn picked(env: &[Term], idx: &[u32]) -> Vec<Term> {
        idx.iter().map(|&i| env[i as usize].clone()).collect()
    }

    fn arg(&mut self, a: &Arg, env: &[Term]) -> Term {
        match a {
            Arg::Var(i) => env[*i as usize].clone(),
            Arg::Const(v) => self.node(v),
            Arg::Lam(info) => self.lambda(info, Self::picked(env, &info.caps)),
            Arg::Delay(info) => self.code(&info.body, &Self::picked(env, &info.caps)),
            Arg::Pap(spec) => self.pap(spec, env),
        }
    }

    fn pap(&mut self, spec: &PapSpec, env: &[Term]) -> Term {
        let f = self.node(&spec.g);
        let args = spec.args.iter().map(|a| self.arg(a, env)).collect();
        apply(f, args)
    }

    fn code(&mut self, c: &Code, env: &[Term]) -> Term {
        let (f, args) = match c {
            Code::Var(i) => return env[*i as usize].clone(),
            Code::Const(v) => return self.node(v),
            Code::Lam(info) => return self.lambda(info, Self::picked(env, &info.caps)),
            Code::Pap(spec) => return self.pap(spec, env),
            Code::App(f, args) => (self.code(f, env), args),
            Code::Call(g, args) => (self.node(g), args),
            Code::CallVar(i, args) => (env[*i as usize].clone(), args),
        };
        let args = args.iter().map(|a| self.arg(a, env)).collect();
        apply(f, args)
    }

    fn value(&mut self, v: &Val) -> Term {
        let mut made = |f: &str, parts: &[&V]| {
            let args = parts.iter().map(|p| self.node(p)).collect();
            apply(var(f), args)
        };
        match v {
            Val::T => var("⊤"),
            Val::F => var("⊥"),
            Val::Nil => var("⊥"),
            Val::Cons(h, t) => made("∷", &[h, t]),
            Val::Pair(a, b) => made("⊗", &[a, b]),
            Val::Int(k) => var(["⋖", "≖", "⋗"][*k as usize]),
            Val::CN(a) => made("𝔮ⁿ", &[a]),
            Val::CS(a) => made("𝔮ˢ", &[a]),
            Val::CA(a, b) => made("𝔮ᵃ", &[a, b]),
            Val::CL(a) => made("𝔮ˡ", &[a]),
            Val::CV(a) => made("𝔮ᵛ", &[a]),
            Val::Fun(f) => self.contents(f),
        }
    }

    /// the expression that a node holds
    fn contents(&mut self, v: &V) -> Term {
        if let Some(t) = self.running.get(&Rc::as_ptr(v)) {
            return t.clone();
        }
        match v.state() {
            St::Done(Val::Fun(f)) if !Rc::ptr_eq(f, v) => self.node(&f.clone()),
            St::Done(x) => self.value(&x.clone()),
            St::Unsure(x) => {
                let x = self.value(&x.clone());
                apply(var("unsureᴷ"), vec![x])
            }
            St::Clo(info, caps) => {
                let info: &'static LamInfo = info;
                let env = self.frame(&caps.to_vec());
                self.lambda(info, env)
            }
            St::Delayed(info, caps) => {
                let info: &'static ThunkInfo = info;
                let env = self.frame(&caps.to_vec());
                self.code(&info.body, &env)
            }
            St::Pap(f, held) => {
                let (f, held) = (f.clone(), held.to_vec());
                let g = self.node(&f);
                let args = self.frame(&held);
                apply(g, args)
            }
            St::Prim(p) => var(prim_name(*p)),
            St::Fail(Err::Undefined) => var(UNDEFINED),
            St::Fail(e) => apply(var("errᴷ"), vec![Term::Str(e.text().to_string())]),
            St::Lazy(_) | St::Running => apply(var("errᴷ"), vec![Term::Str("<<loop>>".to_string())]),
        }
    }
}

fn prim_name(p: Prim) -> &'static str {
    match p {
        Prim::Cons => "∷",
        Prim::Pair => "⊗",
        Prim::CodeN => "𝔮ⁿ",
        Prim::CodeS => "𝔮ˢ",
        Prim::CodeA => "𝔮ᵃ",
        Prim::CodeL => "𝔮ˡ",
        Prim::CodeV => "𝔮ᵛ",
        Prim::Host(h) => host_name(h),
    }
}

fn host_name(h: Host) -> &'static str {
    HOSTS.iter().find(|x| x.1 == h).map_or("", |x| x.0)
}

impl Machine {
    /// write the states of the run from now on; `own`: the constants that the program defines
    pub fn trace(&self, own: &[String], bound: Option<u64>, write: Box<dyn FnMut(u64, Vec<Stmt>)>) {
        let mut names = HashMap::new();
        for (n, v) in &self.globals {
            names.insert(Rc::as_ptr(v), (n.clone(), own.contains(n)));
        }
        let mut t = Tracer { names, hosts: vec![], done: 0, next: 1, bound: bound.unwrap_or(u64::MAX), write };
        let main = self.globals.get("main").cloned();
        self.state(&mut t, None, &[], main.as_ref(), false);
        self.st.borrow_mut().fuel = t.portion();
        *self.tracer.borrow_mut() = Some(t);
    }

    /// the fuel is used up: write the state, and go on unless this is the step bound
    pub(super) fn refuel(&self, body: &'static Code, frame: &[V], conts: &[Cont], unsure: bool) -> Option<u64> {
        let mut guard = self.tracer.borrow_mut();
        let t = guard.as_mut()?;
        self.state(t, Some((body, frame)), conts, self.globals.get("main"), unsure);
        if t.done >= t.bound {
            return None;
        }
        t.next = t.next.saturating_mul(2).max(t.done + 1);
        Some(t.portion())
    }

    /// the last state: what is left of the program when its value has been printed
    pub fn end_trace(&self) {
        if let Some(mut t) = self.tracer.borrow_mut().take() {
            if t.done >= t.bound {
                return; // the state at which the run was halted is written
            }
            t.done -= self.st.borrow().fuel.min(t.done);
            self.state(&mut t, None, &[], self.globals.get("main"), false);
        }
    }

    fn state(&self, t: &mut Tracer, hole: Option<(&'static Code, &[V])>, conts: &[Cont], main: Option<&V>, unsure: bool) {
        let prims = [
            (self.vt.clone(), "⊤"),
            (self.vf.clone(), "⊥"),
            (self.vnil.clone(), "⊥"),
            (self.cons_cb.clone(), "∷"),
            (self.pair_cb.clone(), "⊗"),
            (self.code_cbs[0].clone(), "𝔮ⁿ"),
            (self.code_cbs[1].clone(), "𝔮ˢ"),
            (self.code_cbs[2].clone(), "𝔮ᵃ"),
            (self.code_cbs[3].clone(), "𝔮ˡ"),
            (self.code_cbs[4].clone(), "𝔮ᵛ"),
        ];
        let mut r = Reader { names: &t.names, prims: &prims, given: HashMap::new(), todo: vec![], running: HashMap::new(), bound: 0 };
        let certify = |unsure: bool, x: Term| if unsure { apply(var("unsureᴷ"), vec![x]) } else { x };
        for c in conts {
            if let Cont::Update(v) = c {
                r.running.insert(Rc::as_ptr(v), var("⊥"));
            }
        }
        if let Some((code, frame)) = hole {
            let env = r.frame(frame);
            let mut cur = certify(unsure, r.code(code, &env));
            let mut hosts = t.hosts.iter().rev();
            let mut host = hosts.next();
            for (i, c) in conts.iter().enumerate().rev() {
                while let Some((h, p, a)) = host {
                    if i >= *h {
                        break;
                    }
                    cur = apply(var(host_name(*p)), vec![r.node(a)]);
                    host = hosts.next();
                }
                match c {
                    Cont::Arg(a) => cur = apply(cur, vec![r.node(a)]),
                    Cont::Unsure => cur = certify(true, cur),
                    Cont::Update(v) => {
                        let name = r.node(v);
                        r.running.insert(Rc::as_ptr(v), cur);
                        cur = name;
                    }
                }
            }
        }
        let mut sts: Vec<Stmt> = vec![];
        // the constants of the program that have changed, then the shared nodes that they and main lead to
        let own: Vec<(String, V)> = {
            let mut own: Vec<(String, V)> = self.globals.iter().filter(|(n, v)| t.names.get(&Rc::as_ptr(v)).map_or(false, |x| x.1) && *n != "main").map(|(n, v)| (n.clone(), v.clone())).collect();
            own.sort_by(|a, b| a.0.cmp(&b.0));
            own
        };
        for (n, v) in own.iter().map(|(n, v)| (n.as_str(), v)).chain(main.map(|v| ("main", v))) {
            let running = r.running.contains_key(&Rc::as_ptr(v));
            if running && !matches!(v.state(), St::Running) {
                continue;
            }
            if running {
                // the node has a name of its own inside the state
                let body = r.node(v);
                sts.push(Stmt::Def(n.to_string(), vec![], body));
            } else if !matches!(v.state(), St::Lazy(_) | St::Fail(_) | St::Clo(_, Caps::C0)) {
                let body = r.contents(v);
                sts.push(Stmt::Def(n.to_string(), vec![], body));
            }
        }
        while let Some((n, v)) = r.todo.pop() {
            let body = r.contents(&v);
            sts.push(Stmt::Def(n, vec![], body));
        }
        (t.write)(t.done, sts);
    }
}

impl Program {
    /// write the states of the run of main to a file, in the binary notation
    pub fn trace_to(&self, path: &str, bound: Option<u64>, mode: &str) -> R<()> {
        let mut file = std::fs::File::create(path).map_err(|e| Err::Eval(format!("--trace {}: {}", path, e)))?;
        let (program, mut doc, names) = self.spelled();
        let own: Vec<String> = self.user_statements().iter().filter_map(|s| if let Stmt::Def(n, _, _) = s { Some(n.clone()) } else { None }).collect();
        let head = if mode == "text" { String::new() } else { format!("@out {}\n", mode) };
        let write = move |steps: u64, defs: Vec<Stmt>| {
            let defs: Vec<Stmt> = defs.iter().map(|s| rename_stmt(s, &names)).collect();
            let new: HashSet<&str> = defs.iter().filter_map(|s| if let Stmt::Def(n, _, _) = s { Some(n.as_str()) } else { None }).collect();
            let kept = program.iter().filter(|s| !matches!(s, Stmt::Def(n, _, _) if new.contains(n.as_str())));
            let sts: Vec<Stmt> = kept.chain(&defs).cloned().collect();
            let before = doc.local.len();
            if let Ok(text) = spec_statements_to_bin_text(&sts, &mut doc, true) {
                let _ = std::io::Write::write_all(&mut file, format!("@state {}\n{}{}\n@symbols\n{}@end\n", steps, head, text, doc.render(&[])).as_bytes());
            }
            // the names of the shared nodes belong to this state only
            doc.forget(before);
        };
        self.machine().trace(&own, bound, Box::new(write));
        Ok(())
    }
}
