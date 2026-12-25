//! results.rs -- the primitives of the results of an evaluation (lib/verdict.imo; docs/spec Definitions 7.2 and 7.4, rules (forget), (err)
//! and (undef)), over the interface that the machines of Rustimo and Compimo have in common.
use crate::base::*;
use crate::core::*;

/// fail with a reason, mark as uncertified, reset the bit of a code (!?), demand the bit of a code (!), and  (bothᴷ f x y),  which is
/// (f x y) for a strict f, with both arguments evaluated: a failure of one goes before an undefined other one
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Host {
    Raise,
    Unsure,
    Reset,
    Assert,
    Both,
}

/// the names under which the library declares them, and their numbers of arguments
pub const HOSTS: [(&str, Host, usize); 5] =
    [("errᴷ", Host::Raise, 1), ("unsureᴷ", Host::Unsure, 1), ("resetᴷ", Host::Reset, 1), ("assertᴷ", Host::Assert, 1), ("bothᴷ", Host::Both, 3)];

/// the undefined value (it is no function)
pub const UNDEFINED: &str = "undefᴷ";

/// the strict operations of two numbers (docs/spec Definition 7.2).  An evaluation stops at the first undefined value that it demands; when
/// that is the outcome of a run, the run is made again with these operations evaluating both arguments first, which finds a failure of
/// another demanded argument, if there is one (err dominates ⊥)
pub const STRICT: [&str; 14] = ["⊞", "⊟", "⊠", "÷", "^", "≐", "≠", "≺", "⩽", "≻", "⩾", "gcd", "max", "min"];

impl Machine {
    /// apply a primitive of the results; what it gives is evaluated in its place
    pub fn host(&self, p: Host, args: &[V]) -> R<V> {
        let a = &args[0];
        match p {
            Host::Raise => Err(Err::Refused(self.apart(|| self.text_of(a))?.0)),
            Host::Unsure => {
                self.mark_unsure();
                Ok(a.clone())
            }
            Host::Reset => self.list_value(&self.apart(|| self.to_list(a))?.0),
            Host::Assert => match self.apart(|| self.to_list(a)) {
                Ok((ds, false)) => self.list_value(&ds),
                Ok((_, true)) => Err(Err::Refused("! refuses an uncertified value: a guard it passed is undetermined at its budget".to_string())),
                Err(Err::Undefined) => Err(Err::Refused("! refuses an undefined value: a mapping was applied outside its domain".to_string())),
                Err(e) => Err(e),
            },
            Host::Both => {
                self.both(&args[1], &args[2])?;
                Ok(self.app(a, &args[1..]))
            }
        }
    }

    /// evaluate two numbers: a failure of one goes before an undefined other one
    pub fn both(&self, x: &V, y: &V) -> R<()> {
        let mut undefined = false;
        for v in [x, y] {
            match self.apart(|| self.to_pair(&self.call_g("⊜", &[v.clone()])?).and_then(|(z, m)| Ok((self.to_list(&z)?, self.to_list(&m)?)))) {
                Err(Err::Undefined) => undefined = true,
                r => {
                    r?;
                }
            }
        }
        if undefined { Err(Err::Undefined) } else { Ok(()) }
    }

    /// a 𝕊 value -> text
    pub fn text_of(&self, v: &V) -> R<String> {
        let mut out = String::new();
        let mut cur = v.clone();
        loop {
            match self.cell_or_nil(&cur)? {
                Val::Cons(h, t) => {
                    out.push(self.char_code(&h)?.and_then(char::from_u32).unwrap_or('\u{fffd}'));
                    cur = t;
                }
                Val::Nil => return Ok(out),
                _ => return Err(Err::Eval("a text was expected".to_string())),
            }
        }
    }

    /// the code point of a 𝕮 value (a natural number, as a ℚ[i] pair whose canonical form is (n, 1)), if it is one
    pub fn char_code(&self, v: &V) -> R<Option<u32>> {
        let (mut z, m) = self.to_pair(v)?;
        if self.to_list(&m)? != vec![1u8] {
            let (n, d) = self.to_pair(&self.call_g("⊜", &[v.clone()])?)?; // (n, 1) is its own canonical form
            if self.to_list(&d)? != vec![1u8] {
                return Ok(None);
            }
            z = n;
        }
        let zd = self.to_list(&z)?;
        Ok(match val_digits_small(&zd) {
            Some((re, 0)) if (0..=0x110000).contains(&re) => Some(re as u32),
            _ => None,
        })
    }
}
