//! main.rs -- command line of Rustimo, the Rust interpreter of i-1 (counterpart of pymo/i1.py).
//!
//!   rustimo run     FILE... [SETTING...]   run the program: evaluate `main` and print it (also:  rustimo FILE...)
//!   rustimo check   FILE...                                load the prelude and FILE(s), run the class checker
//!   rustimo translate FILE... --to spec|bin                  re-spell the checked program (prelude excluded); `bin` also prints the local symbol table
//!   rustimo eval    FILE... NAME [N]                       evaluate NAME and print it by its declared class
//!   rustimo text    FILE... NAME                           evaluate NAME as a String and print it
//!   rustimo serve   FILE...                                load FILE(s) and answer requests on standard input (tests/core_serve.py)
//!
//! The commands, options and output are those of the other cores: Pymo (python3 pymo/i1.py), Cimo and Compimo.
mod alloc;
mod base;
mod bigint;
mod core;
mod data;
mod hum;
mod layers;
mod output;
mod program;
mod quote;
mod results;
mod serve;
mod settings;
mod syntax;
mod classes;

use crate::base::*;
use crate::bigint::{Int, Rat};
use crate::core::*;
use crate::hum::spec_name;
use crate::output::*;
use crate::program::*;
use crate::settings::*;
use crate::syntax::*;
use std::io::{IsTerminal, Write};
use std::path::Path;

#[global_allocator]
static GLOBAL: alloc::Alloc = alloc::Alloc;

const USAGE: &str = "rustimo -- Rustimo, the Rust interpreter of i-1 (same commands and output as Pymo, Cimo and Compimo)

  rustimo run     FILE... [SETTING...]   run the program: evaluate `main` and print it (also:  rustimo FILE...)
  rustimo check   FILE...                                load the prelude and FILE(s), run the class checker
  rustimo translate FILE... --to spec|bin                  re-spell the checked program (prelude excluded); `bin` also prints the local symbol table
  rustimo eval    FILE... NAME [N]                       evaluate NAME and print it by its declared class (value, stream element N, tree, string, Bool)
  rustimo text    FILE... NAME                           evaluate NAME as a String and print it
  rustimo serve   FILE...                                load FILE(s) and answer requests on standard input (tests/core_serve.py)

Settings of a run (they never change its result):
  --out bin|spec|hum|text   how the result is written: its code, a term in the spec or the human notation, or the text itself.  Without it:
                            an `@out …` line in the program, else text for a String or a Char, else the notation main is written in
  --n N                     the element of a stream, or the approximation of a real number, that is printed (default 10)
  --verdict                 say on standard error whether the result is certified:  certified: T, certified: U or certified: undefined
  --strict                  status 1 for a result that is uncertified or undefined
  --steps N, --timeout S    stop the run after N reduction steps, after S seconds
  --trace FILE              write the states of the run to FILE, each one a program in the binary notation
Exit status: 0 a result, 1 a failure (the reason is on standard error), 2 a usage error, 4 the run was halted by a bound.

FILE notation follows the extension:  x.imo / x.spec.imo = spec,  x.hum.imo = human,  x.bin.imo = binary (prelude.bin.imo is trusted).
";

/// standard output: a terminal sees the output as it is produced, a pipe gets blocks
struct Out {
    w: std::io::BufWriter<std::io::Stdout>,
    tty: bool,
}

impl Out {
    fn new() -> Out {
        let so = std::io::stdout();
        let tty = so.is_terminal();
        Out { w: std::io::BufWriter::with_capacity(1 << 16, so), tty }
    }
    fn put(&mut self, s: &str) {
        let _ = self.w.write_all(s.as_bytes());
        if self.tty {
            let _ = self.w.flush();
        }
    }
    fn line(&mut self, s: &str) {
        self.put(s);
        self.put("\n");
    }
    fn flush(&mut self) {
        let _ = self.w.flush();
    }
}

fn load_files(files: &[String], build: bool) -> R<Program> {
    let mut srcs = vec![];
    for f in files {
        let text = read_utf8(f).map_err(|e| Err::Parse(format!("{}: {}", f, io_reason(&e))))?;
        srcs.push(SourceFile { path: f.clone(), text });
    }
    let prelude: Vec<String> = files.iter().filter(|f| f.ends_with("prelude.bin.imo")).cloned().collect();
    let mut p = load_program(&srcs, &prelude, prelude.is_empty())?;
    let missing = p.missing()?;
    if !missing.is_empty() {
        return parse_err(format!("these symbols are used and not defined: {}", missing.join(" ")));
    }
    if build && p.errors.is_empty() {
        p.build(&[])?;
        p.register()?;
    }
    Ok(p)
}

fn io_reason(e: &std::io::Error) -> String {
    match e.kind() {
        std::io::ErrorKind::InvalidData => e.to_string(),
        std::io::ErrorKind::NotFound => "the file does not exist".to_string(),
        std::io::ErrorKind::IsADirectory => "this is a directory, not a file".to_string(),
        std::io::ErrorKind::PermissionDenied => "the file may not be read".to_string(),
        _ => "the file could not be read".to_string(),
    }
}

fn report_errors(out: &mut Out, p: &Program) {
    for (f, w, m) in &p.errors {
        // the record of a class is the declaration of the class
        let record = ["𝔎‹", "ℭ‹"].iter().find_map(|r| w.strip_prefix(*r)).and_then(|w| w.strip_suffix('›'));
        let w = &record.map_or(w.clone(), |c| format!("class {}", c));
        let text = if m.starts_with(w.as_str()) || m.ends_with(" is defined twice") { m.clone() } else { format!("{}: {}", w, m) };
        out.line(&format!("error in {}: {}", basename(f), text));
    }
}

// ---------------------------------------------------------------- values of ℚ[i], as Pymo shows them
struct Q {
    re: Rat,
    im: Rat,
}

fn qval(m: &Machine, v: &V) -> R<Q> {
    let (p, d) = m.to_pair(v)?;
    let (a0, a1) = m.gi_of(&p)?;
    let (b0, b1) = m.gi_of(&d)?;
    let n = b0.mul(&b0).add(&b1.mul(&b1));
    if n.is_zero() {
        return Err(Err::Eval("Ratio has zero denominator".to_string()));
    }
    Ok(Q { re: Rat::new(a0.mul(&b0).add(&a1.mul(&b1)), n.clone()), im: Rat::new(a1.mul(&b0).sub(&a0.mul(&b1)), n) })
}

fn show_frac(r: &Rat) -> String {
    if r.is_int() {
        r.num.to_dec()
    } else {
        format!("{}/{}", r.num.to_dec(), r.den.to_dec())
    }
}

fn qfmt(m: &Machine, v: &V) -> R<String> {
    let q = qval(m, v)?;
    let s = if q.im.is_zero() { show_frac(&q.re) } else { format!("{} + {} i", show_frac(&q.re), show_frac(&q.im)) };
    let tail = if q.im.is_zero() { String::new() } else { format!(" + {} i", fmt_g(12, q.im.to_f64())) };
    Ok(format!("{}   (≈ {}{})", s, fmt_g(12, q.re.to_f64()), tail))
}

fn sfmt(m: &Machine, v: &V) -> R<String> {
    let mut out = String::new();
    let mut cur = v.clone();
    loop {
        match m.cell_or_nil(&cur)? {
            Val::Cons(h, t) => {
                let q = qval(m, &h)?;
                let k = q.re.truncate().to_i64().unwrap_or(0xfffd);
                out.push(u32::try_from(k).ok().and_then(char::from_u32).unwrap_or('\u{fffd}'));
                cur = t;
            }
            _ => return Ok(out),
        }
    }
}

fn tfmt(p: &Program, v: &V, n: Option<usize>) -> R<String> {
    let m = p.machine();
    let left_f = p.val("◀")?;
    let right_f = p.val("▶")?;
    let is_left = m.app(&left_f, &[v.clone()]);
    if m.to_bool(&is_left)? {
        let r = m.app(&right_f, &[v.clone()]);
        let (a, b) = m.to_pair(&r)?;
        Ok(format!("⟨{}, {}⟩", tfmt(p, &a, n)?, tfmt(p, &b, n)?))
    } else {
        let leaf0 = m.app(&right_f, &[v.clone()]);
        let leaf = match n {
            Some(k) => m.stream_nth(&leaf0, k)?,
            None => leaf0,
        };
        let q = qval(m, &leaf)?;
        Ok(match n {
            Some(_) => format!("{}{}", fmt_g(10, q.re.to_f64()), if q.im.is_zero() { String::new() } else { format!(" + {} i", fmt_g(10, q.im.to_f64())) }),
            None => {
                if q.im.is_zero() {
                    show_frac(&q.re)
                } else {
                    format!("({} + {} i)", show_frac(&q.re), show_frac(&q.im))
                }
            }
        })
    }
}

/// evaluate NAME and print it according to its declared class
fn show_name(p: &Program, name: &str, n: Option<usize>) -> R<String> {
    let c = &p.checker;
    let m = p.machine();
    let cls = match c.sigs.get(name).and_then(|v| v.first()) {
        Some(t) => c.norm(t),
        None => return Err(Err::Eval("Prelude.head: empty list".to_string())),
    };
    let v = p.val(name)?;
    let hd = match &cls {
        Ty::K(h, _) => h.as_str(),
        _ => "",
    };
    match &cls {
        Ty::K(h, _) if h == "𝔖" || h == "ℝ" => {
            let k = n.unwrap_or(10);
            return Ok(format!("element {} of the stream:  {}", k, qfmt(m, &m.stream_nth(&v, k)?)?));
        }
        Ty::K(h, a) if h == "𝔏" && a.len() == 1 && matches!(&a[0], Ty::K(x, _) if x == "𝕮") => return sfmt(m, &v),
        Ty::K(h, a) if h == "𝔗" && a.len() == 1 => {
            let streams = matches!(&a[0], Ty::K(x, _) if x == "𝔖");
            let k = n.unwrap_or(10);
            let body = tfmt(p, &v, if streams { Some(k) } else { None })?;
            return Ok(format!("{}{}", if streams { format!("element {} of each leaf:  ", k) } else { String::new() }, body));
        }
        _ => {}
    }
    if hd == "𝔹" {
        return Ok(if m.to_bool(&v)? { "true" } else { "false" }.to_string());
    }
    if show_type(&cls).contains('Ω') {
        return Printer::new(p, "hum", 10).show_value(&v, &cls);
    }
    qfmt(m, &v)
}

// ---------------------------------------------------------------- commands
fn read_int(s: &str) -> R<usize> {
    s.trim().parse::<usize>().map_err(|_| Err::Eval("Prelude.read: no parse".to_string()))
}

/// a definition by `unknown` was demanded: the message  x unknown  goes to the standard error (it is not part of the result), status 1
fn demanded(out: &mut Out, m: &str) -> R<i32> {
    out.flush();
    eprintln!("{}", m);
    Ok(1)
}

fn run_cmd(out: &mut Out, args0: &[String]) -> R<i32> {
    let (set, rest) = match parse_settings(args0) {
        Ok(x) => x,
        Err(m) => {
            eprintln!("{}", m);
            return Ok(2);
        }
    };
    let p = load_files(&rest, true)?;
    if !p.errors.is_empty() {
        report_errors(out, &p);
        return Ok(1);
    }
    start_clock(set.timeout);
    if let Some(file) = &set.trace {
        p.trace_to(file, set.steps, &output_mode(&p, set.out.as_deref(), "main"))?;
    } else if let Some(n) = set.steps {
        p.machine().bound(n);
    }
    let mut r = run_main(&p, set.out.as_deref(), set.n, &mut |s| out.put(s));
    if matches!(r, Err(Err::Undefined)) {
        // err dominates ⊥: is another argument of a strict operation a failure?
        let mut again = load_files(&rest, false)?;
        again.build(&[])?;
        if let Some(m) = again.machine.as_mut() {
            m.dominate = true;
            m.bound(set.steps.unwrap_or(u64::MAX));
        }
        if let Err(e @ Err::Refused(_)) = run_main(&again, set.out.as_deref(), set.n, &mut |_| ()) {
            r = Err(e);
        }
    }
    out.flush();
    p.machine().end_trace();
    finish(&set, r, p.machine().take_unsure())
}

fn translate_cmd(out: &mut Out, rest: &[String]) -> R<i32> {
    let to = match rest.iter().position(|a| a == "--to") {
        Some(i) if i + 1 < rest.len() => rest[i + 1].clone(),
        _ => return Err(Err::Eval("--to is missing".to_string())),
    };
    let files: Vec<String> = rest.iter().filter(|x| *x != "--to" && **x != to).cloned().collect();
    let mut p = load_files(&files, false)?;
    if !p.errors.is_empty() {
        report_errors(out, &p);
        return Ok(1);
    }
    if to == "spec" {
        out.put(&p.spec_text());
    } else {
        let t = p.bin_text()?;
        out.put(&t);
        if !p.doc1.local.is_empty() {
            out.put(&format!("\n{}", p.local_table()));
        }
    }
    Ok(0)
}

fn query_cmd(out: &mut Out, cmd: &str, rest: &[String]) -> R<i32> {
    let (files, name, n): (Vec<String>, Option<String>, Option<usize>) = if cmd == "check" {
        (rest.to_vec(), None, None)
    } else {
        let fs: Vec<String> = rest.iter().filter(|x| Path::new(x.as_str()).is_file()).cloned().collect();
        let tl: Vec<&String> = rest.iter().filter(|x| !Path::new(x.as_str()).is_file()).collect();
        if tl.is_empty() {
            return parse_err("a name is expected");
        }
        let n = match tl.get(1) {
            Some(k) => Some(read_int(k)?),
            None => None,
        };
        (fs, Some(tl[0].clone()), n)
    };
    let p = load_files(&files, true)?;
    if !p.errors.is_empty() {
        report_errors(out, &p);
        return Ok(1);
    }
    if cmd == "check" {
        out.line(&format!("ok: {} statements checked", p.user_statements().len()));
        return Ok(0);
    }
    let nm = spec_name(&p.hum, name.as_deref().unwrap_or(""));
    let r: R<String> = if cmd == "text" { p.val(&nm).and_then(|v| sfmt(p.machine(), &v)) } else { show_name(&p, &nm, n) };
    match r {
        Ok(s) => {
            out.line(&s);
            Ok(0)
        }
        Err(Err::Placeholder(m)) | Err(Err::Refused(m)) => demanded(out, &m),
        Err(Err::Demand(m)) | Err(Err::Print(m)) => {
            out.line(&format!("error: {}", m));
            Ok(1)
        }
        Err(e) => Err(e),
    }
}

/// load the program and serve requests about its values: the protocol of serve.rs
fn serve_cmd(out: &mut Out, files: &[String]) -> R<i32> {
    let p = load_files(files, true)?;
    if !p.errors.is_empty() {
        out.line(&format!("ERRORS {}", p.errors.len()));
        for (f, w, m) in &p.errors {
            let m1: String = m.chars().map(|c| if c == '\n' || c == '\t' { ' ' } else { c }).collect();
            out.line(&format!("{}\t{}\t{}", f, w, m1));
        }
        out.flush();
        return Ok(1);
    }
    out.line("OK");
    out.flush();
    serve::serve(&p)?;
    Ok(0)
}

fn dispatch(out: &mut Out, args: &[String]) -> R<i32> {
    if args.is_empty() {
        out.put(USAGE);
        return Ok(0);
    }
    if args[0] == "-h" || args[0] == "--help" {
        out.put(USAGE);
        return Ok(0);
    }
    let cmd = args[0].as_str();
    let known = ["run", "check", "eval", "text", "translate", "serve"];
    let (cmd2, rest): (&str, &[String]) = if !known.contains(&cmd) && Path::new(cmd).is_file() { ("run", args) } else { (cmd, &args[1..]) };
    match cmd2 {
        "run" => run_cmd(out, rest),
        "serve" => serve_cmd(out, rest),
        "translate" => translate_cmd(out, rest),
        "check" | "eval" | "text" => query_cmd(out, cmd2, rest),
        _ => {
            out.put(USAGE);
            Ok(2)
        }
    }
}

fn real_main(args: Vec<String>) -> i32 {
    let mut out = Out::new();
    let code = match dispatch(&mut out, &args) {
        Ok(c) => c,
        Err(e) => {
            out.flush();
            eprintln!("rustimo: {}", e.text());
            1
        }
    };
    out.flush();
    code
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    // the evaluator keeps its stack on the heap; the host recursion (reading, checking, printing nested terms) gets a large stack,
    // the largest the system gives (the memory is only used as deep as the recursion goes)
    for mb in [1024usize, 256, 64, 16] {
        let a = args.clone();
        if let Ok(child) = std::thread::Builder::new().stack_size(mb << 20).spawn(move || real_main(a)) {
            // a panic (a bug of the interpreter, not an error of a program) is an exit with status 1, as the crash of the host is in the other cores
            let code = child.join().unwrap_or(1);
            std::process::exit(code);
        }
    }
    eprintln!("rustimo: cannot start the interpreter thread");
    std::process::exit(1);
}

#[allow(dead_code)]
fn _unused(_: &Int) {}
