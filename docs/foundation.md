# The foundation: sets and fields of mathematics, not types

This language has no types. A declaration does not say how a value is stored or which operations a compiler lets you apply to it. It says
**which set of mathematics the value is an element of**:

```text
x in S          x is an element of S
```

`S` is a set in the ordinary sense: the field ℝ of real numbers, the field ℚ, the ring ℤ, the set ℕ, a residue ring ℤ/n, a finite
field, a set you define by a statement about its elements. What may be done with `x`, and what is true of it, follows from the
mathematics of `S`. The equation x² = 6 has two solutions in the field ℝ and none in the field ℚ, so the language answers
differently for the two:

```imo
x in \RR := sym "x"
y in \QQ := sym "y"
main in List(Prop) := [x^2 == 6, y^2 == 6]
```
```text
[x == -sqrt(6) or x == sqrt(6), false]
```

The complete definition is the specification, [`docs/spec/i-1-spec.pdf`](spec/i-1-spec.pdf). This guide explains the same ideas with
programs that you can run. Every program on this page is run by `tests/test_spec.py --part guide`, and its output is compared with
the text shown under it.

## 1. The sets you start from

| Written | Set | Structure |
|---|---|---|
| `\CC` | ℂ, the complex numbers | field |
| `\RR` | ℝ, the real numbers | ordered field |
| `\Q` | ℚ(i), the numbers a + bi with rational a, b | field |
| `\QQ` | ℚ, the rational numbers | ordered field |
| `\Z` | ℤ[i], the Gaussian integers | ring |
| `\ZZ` | ℤ, the integers | ordered ring |
| `\NN` | ℕ, the natural numbers, 0 included | ordered semiring |

From these the library builds others: `Zmod(n)` (the ring ℤ/n), finite fields, polynomials, matrices, pairs, lists, finite sets
(`Set(S)`), finite mappings (`Map(S, T)`), sets given by a statement (`Cls(S)`), statements themselves (`Prop`), truth values (`Bool`)
and verdicts (`Verdict`). A program adds its own; see sections 6 and 7.

A name is declared before it is used, and declared once. The second declaration of an occupied name is an error, and so is the use of
a library name for something else.

## 2. Elements are written as codes

Every value has a **code**, a string of the digits 0 and 1. The notation is positional with the base i − 1, in which every Gaussian
integer has exactly one representation. The same string can be read in two ways:

* its **value** is the Gaussian integer that it denotes in base i − 1;
* its **position** is the place of the string in the list of all codes, that is, the string read in base 2.

A set of mathematics is therefore given together with the way its elements are represented by codes, and an element of the set is
recovered from its code only when the set is named. The code `1101` is the number 3 in ℕ. Whether a string is the code of an element is
checked:

```imo
main in List(Code) := map(n in \NN |-> code_of_value(n), [1, 2, 3, 4, 5])
```
```text
[code("1"), code("1100"), code("1101"), code("111010000"), code("111010001")]
```

```imo
main in Pair(\NN, \NN) := (? 5) in Pair(\NN, \NN)
```
```text
the code 111010001 is not the code of an element of Pair(\NN, \NN)
[1]
```

The number in brackets is the exit status of the program (section 9).

## 3. Forgetting, and going back

The language keeps a record of every value: its code, the set it is an element of, and whether every condition on the way to it was
established (whether the value is **certified**, section 6). Three operators act on this record. None of them changes the code:

| Operator | Name | What it does |
|---|---|---|
| `? x` | forget | forgets the set. The certificate stays |
| `!? x` | forget thoroughly | forgets the set and the history of the conditions. The result counts as certified |
| `! x` | assert | demands the certificate: the value of `x` if `x` is certified, otherwise an error |

`!?` is the only operator that raises a certificate without evidence. The places where a program writes `!?` are therefore exactly
the places where you have to trust its author.

A forgotten value belongs to no set, so it has to be read again before it can be used. `(c) in S` reads it as the element of `S` with
the code `c`, and it is an error if there is no such element:

```imo
main in String := (? 65) in String
```
```text
A
```

`!` refuses a value that rests on an undecided condition. It never turns "not known" into "true":

```imo
Mersenne in Cls(\NN) := {p in \NN | exists k in \NN within 500 . p == 2^k - 1}
main in \NN := !((30) in Mersenne)
```
```text
! refuses an uncertified value: a guard it passed is undetermined at its budget
[1]
```

## 4. Statements, and the only evaluator

`main` is the one evaluator. There is no command to simplify, to solve or to decide, because printing a value *is* its evaluation. A
statement prints as its simplest equivalent statement, and a set as the simplest description of its elements:

```imo
main in Cls(\RR) := {x in \RR | x^3 - 2*x < 0 or x == 5}
```
```text
{x in \RR | x < -sqrt(2) or (0 < x and x < sqrt(2)) or x == 5}
```

A **free parameter** is an arbitrary element of a set. There are two ways to declare it:

* `x in \RR := sym "x"` on a line of its own. The name `x` is then occupied in the whole program.
* `[{(sym "x") in \RR}] φ` in front of the statement `φ`. The name is bound in `φ` only.

```imo
main in Prop := [{(sym "x") in \RR}] x^2 == 6
```
```text
x == -sqrt(6) or x == sqrt(6)
```

A name whose definition is not known yet is declared with `unknown`. The program is accepted, and whatever needs the name reports it:

```imo
n in \NN := unknown "n"
main in \NN := n + 1
```
```text
n unknown
[1]
```

### Equality and identity

| Written | Meaning |
|---|---|
| `a == b`, `a /= b` | equality in the set, and its negation |
| `a < b`, `a <= b`, `a > b`, `a >= b` | the order of ℕ, ℤ, ℚ or ℝ |
| `a != b` | the two **codes** are the same string |
| `a /!= b` | the two codes are different strings |

`!=` is an assertion of identity. It is not the "not equal" of other languages, which is written `/=` here. Two different codes can
represent the same element, for example when a set identifies integers that are congruent modulo 5 (section 7 explains `class`):

```imo
class Mod5 from \ZZ := setoid(a in \ZZ |-> b in \ZZ |-> ((a - b) mod 5 == 0) in Verdict)
main in List(Verdict) := [to_Mod5(1) == to_Mod5(6), to_Mod5(1) != to_Mod5(6)]
```
```text
[true, false]
```

## 5. True, false, undetermined

A question has one of three answers: **true**, **false** or **undetermined**. The third is not a failure. It is the correct answer when
neither of the other two has been established, for instance when a search was limited. `Verdict` is the set of these three answers.

A quantifier over an infinite set is decided by the theory of that set where there is a decision procedure:

```imo
main in Prop := forall x in \RR . x^2 >= 0
```
```text
true
```

Otherwise the search gets a **budget**, written `within`. The budget is a position in the list of codes (section 2) and not a number of
elements: `within 500` covers the natural numbers whose codes have a position up to 500, which are 0 to 19. A witness inside the budget
proves an existential statement. The absence of a witness proves nothing:

```imo
Mersenne in Cls(\NN) := {p in \NN | exists k in \NN within 500 . p == 2^k - 1}
main in List(Verdict) := [member(31, Mersenne), member(30, Mersenne)]
```
```text
[true, undetermined]
```

## 6. Strict bounds: every definition states where it holds

A declaration of a function names the set on which the function is defined, and the function has no value anywhere else:

```imo
Even in Cls(\NN) := {n in \NN | n mod 2 == 0}
half(n) in Even -> \NN := n div 2
main in \NN := half(7)
```
```text
7 is not an element of Even
[1]
```

The specification calls the pair of a condition and a set the **label** of a value: the condition (the *guard*) says when the value
exists, the set says what it is an element of. Guards are checked when a value is used. The outcome of a program is one of these:

* **a value**, an element of the declared set;
* **an error**, with the reason: a guard is false, a string is not the code of an element, `!` met an uncertified value, or a function
  of the library got an argument outside its bounds (`hd([])`, the inverse of a singular matrix, a "field" modulo 12);
* **no value**, when the program asked for something that is undefined, such as a mapping outside its domain;
* **a halted run**, when a limit that you set was reached.

A guard can also be undetermined. The value is still printed, but it is not **certified**. `--verdict` reports the certificate
(`T` certified, `U` not certified). `--strict` leaves the result as it is and ends the run with the exit status 1 when the result is not
certified, so that a script cannot mistake it for an established one:

```imo --verdict
Mersenne in Cls(\NN) := {p in \NN | exists k in \NN within 500 . p == 2^k - 1}
main in Mersenne := 30
```
```text
30
certified: U
```

```imo --strict
Mersenne in Cls(\NN) := {p in \NN | exists k in \NN within 500 . p == 2^k - 1}
main in Mersenne := 30
```
```text
30
uncertified
[1]
```

One bound is total by convention: division by zero has the value 0, in every set with a division (rule R17 of the specification).
The convention keeps division a function on the whole field. A theorem about x/y that needs y ≠ 0 still needs that condition.

## 7. New sets

**A set given by a statement.** `{x in S | φ}` is a subset of `S`. Two such sets are equal when they have the same elements, however
they were described:

```imo
main in Prop := {n in \ZZ | n^2 < 5} == {-2, -1, 0, 1, 2}
```
```text
true
```

**A finite mapping** is a finite set of pairs, written `{1 |-> 1, 2 |-> 4}`. It has no value outside its domain.

**A set made from another one** is declared with `class`. The declaration says how the new set arises from the old one:

| Definition | The new set |
|---|---|
| `subclass(test)` | the elements that pass the test |
| `quotient(nf)` | the old set, with elements identified when `nf` gives the same normal form |
| `setoid(eq)` | the old set, with elements identified by the equivalence relation `eq` |
| `transport(f, g, R)` | the old set, with its elements represented through a bijection `f` with the inverse `g` |

```imo
class Hour from \NN := quotient(n in \NN |-> n mod 24)
main in Prop := to_Hour(27) == to_Hour(3)
```
```text
true
```

The declaration of `Hour` also defines `to_Hour`, from ℕ to the new set, and `from_Hour`, which returns the normal form. That the
operations you define on such a set respect the identification is a law. The language does not take it for granted: until the law is
proved, results that depend on it are not certified.

**A disjoint union** is declared with `data`:

```imo
data Shape = Disc(\QQ) | Box(\QQ, \QQ)
main in Prop := Disc(1/2) == Box(1, 1/2)
```
```text
false
```

## 8. Real and complex numbers

A real number is a stream of rational approximations with a **modulus**, a function that says how far to go for a given precision. An
algebraic number such as √2 is handled exactly, so equalities between algebraic numbers are decided:

```imo --verdict
main in Verdict := sqrt(2)*sqrt(3) == sqrt(6)
```
```text
true
certified: T
```

Equality of two arbitrary real numbers cannot be decided by any algorithm. When the approximations do not separate two numbers, and no
rule of the prover applies, the answer is `undetermined`. A real number that has no exact form is printed as one of its
approximations, and the output says which one:

```imo
main in \RR := sqrt(2)*sqrt(3)
```
```text
320913/131072   -- element 10 of the stream, ≈ 2.448371887207
```

## 9. Running a program

```text
rustimo run program.hum.imo [--verdict] [--strict] [--steps N] [--timeout SECONDS] [--out bin|spec|hum|text]
```

| Exit status | Meaning |
|---|---|
| 0 | the program has a value, and it was printed (an undefined value prints nothing) |
| 1 | an error: the program is refused, or a guard is false, or `--strict` met an uncertified result |
| 2 | the command line is wrong |
| 4 | the run was halted at a bound that you set |

A run that is halted has no result. It is never reported as `false` or as `undetermined`, because those are answers.

## 10. Where to go on

* [`examples/foundation.hum.imo`](../examples/foundation.hum.imo) uses most of this page in one program.
* [`docs/predicates.md`](predicates.md) explains how statements are simplified.
* [`docs/authoring.md`](authoring.md) shows how to write programs and library modules.
* [`docs/spec/i-1-spec.pdf`](spec/i-1-spec.pdf) is the definition. Where a document or an implementation disagrees with it, the
  specification is right.
