//! settings.rs -- the settings of a run (docs/spec §10.3, §16.6) and how a run ends; shared by Rustimo and Compimo.
//!
//! A setting never changes the program, the class checking or the result: presentation (--out, --n, --verdict, --strict), tracing
//! (--trace) and resource bounds (--steps, --timeout).  Exit statuses: 0 a result, 1 a failure, 2 a usage error, 4 a halted run.
use crate::base::*;
use crate::output::MODES;

#[derive(Default)]
pub struct Settings {
    pub out: Option<String>,
    pub n: Option<usize>,
    pub verdict: bool,
    pub strict: bool,
    pub trace: Option<String>,
    pub steps: Option<u64>,
    pub timeout: Option<f64>,
}

/// the natural number that is the value of an option (one beyond the machine integers is a bound that is never reached)
fn natural(option: &str, x: &str) -> Result<u64, String> {
    let x = x.trim();
    if x.is_empty() || !x.bytes().all(|b| b.is_ascii_digit()) {
        return Err(format!("{} takes a natural number", option));
    }
    Ok(x.parse().unwrap_or(u64::MAX))
}

/// the settings and the remaining arguments, or the message of a usage error
pub fn parse_settings(args: &[String]) -> Result<(Settings, Vec<String>), String> {
    let mut s = Settings::default();
    let mut rest = vec![];
    let mut it = args.iter();
    while let Some(a) = it.next() {
        let mut value = |what: &str| it.next().cloned().ok_or_else(|| format!("{} takes {}", a, what));
        match a.as_str() {
            "--verdict" => s.verdict = true,
            "--strict" => s.strict = true,
            "--out" => {
                let modes = format!("one of {}", MODES.join(", "));
                let m = value(&modes)?;
                if !MODES.contains(&m.as_str()) {
                    return Err(format!("--out takes {}", modes));
                }
                s.out = Some(m);
            }
            "--n" => s.n = Some(natural(a, &value("a natural number")?)? as usize),
            "--trace" => s.trace = Some(value("a file")?),
            "--steps" => s.steps = Some(natural(a, &value("a natural number")?)?),
            "--timeout" => {
                let t: f64 = value("a number of seconds")?.trim().parse().map_err(|_| "--timeout takes a number of seconds".to_string())?;
                if !t.is_finite() || t < 0.0 {
                    return Err("--timeout takes a number of seconds".to_string());
                }
                s.timeout = Some(t);
            }
            _ => rest.push(a.clone()),
        }
    }
    Ok((s, rest))
}

/// a time bound: the run is halted when it is still going on after that many seconds
pub fn start_clock(seconds: Option<f64>) {
    if let Some(s) = seconds {
        std::thread::spawn(move || {
            std::thread::sleep(std::time::Duration::from_secs_f64(s));
            eprintln!("halted: the time bound of {} s was reached; the run has no result", s);
            std::process::exit(4);
        });
    }
}

/// how the run ended: the messages on the standard error and the exit status; `unsure`: the result has the certified bit U
pub fn finish(s: &Settings, r: R<String>, unsure: bool) -> R<i32> {
    let report = |t: &str| {
        if s.verdict {
            eprintln!("certified: {}", t);
        }
    };
    let policy = || {
        if s.strict {
            eprintln!("uncertified");
        }
        Ok(if s.strict { 1 } else { 0 })
    };
    match r {
        Ok(_) if unsure => {
            report("U");
            policy()
        }
        Ok(_) => {
            report("T");
            Ok(0)
        }
        Err(Err::Undefined) => {
            report("undefined");
            policy()
        }
        Err(Err::Placeholder(m)) | Err(Err::Refused(m)) => {
            eprintln!("{}", m);
            Ok(1)
        }
        Err(Err::Print(m)) | Err(Err::Demand(m)) => {
            eprintln!("error: {}", m);
            Ok(1)
        }
        Err(Err::Halted(m)) => {
            eprintln!("halted: {}", m);
            Ok(4)
        }
        Err(e) => Err(e),
    }
}
