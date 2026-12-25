
---

## 16. Implementation and tests

### 16.1 Pipeline

```mermaid
flowchart TD
    F["files: x.bin.imo · x.imo · x.hum.imo<br/>(+ @bin/@spec/@hum sections)"] --> RD["notation readers<br/>layers.py · hum.py · syntax.py"]
    D1["docs/doc1.sbl"] --> RD
    D2["docs/doc2.sbl"] --> RD
    RD --> ST["statements: declarations · definitions · facts"]
    ST --> CK["checker of the declarations<br/>classes.py"]
    CK --> QU["statements quoted as numeric codes<br/>quote.py"]
    QU --> ER["erasure: only the conditions of the sets remain, literals become numerals<br/>syntax.py"]
    ER --> EV["lazy evaluator (call-by-need, compiled to Python)<br/>imo_core.py"]
    EV --> OUT["main printed as text or a normal-form term in bin / spec / hum<br/>output.py · i1.py"]
```

The diagram names the modules of Pymo; Rustimo, Cimo and the front end of Compimo have the same stages in the same order ([§16.5](#165-the-four-implementations-and-the-shared-test-suite)).

### 16.2 Files

Lines are counted when this README is assembled (`pymo/mkreadme.py`), over every file of the repository that git tracks or has not been told to ignore; `README.md` itself, which is assembled from `readme/part1.md` … `part8.md`, is not counted.  A file column with braces or a star names a *bundle*: its files are counted together and not listed one by one.

{{LOC}}

### 16.3 Test-suites

Thirty-four suites, each a plain script, and **shared by the implementations** ([§2.1](#21-three-interpreters-and-a-compiler)).

* **The specification.**  `tests/test_spec.py` holds the test obligations T1–T30 of the specification (its section 18.2) and runs on all four: `--core pymo`, `rustimo`, `cimo` or `compimo`.  It also runs every program of [`docs/foundation.md`](docs/foundation.md) and compares the output with the text.
* **The library.**  Most suites use only the program-and-value API of `tests/harness.py` and run on Pymo and Rustimo alike: `python3 tests/test_poly.py` runs on Pymo, `python3 tests/test_poly.py --core rustimo` on Rustimo (`tests/core_serve.py` starts `rustimo serve`, and the suite decodes the digit strings, truth values and list and pair shapes that come back; every decision about a value is made by the core under test).
* **The Python API of Pymo.**  A few suites test the readers, the checker, the printer and the quoting of Pymo itself and run on Pymo only.  What they check has command-line counterparts among the cases of `tests/conformance`, which run on all four ([§16.5](#165-the-four-implementations-and-the-shared-test-suite)).

`python3 tests/run_suites.py` runs every suite on Pymo and Rustimo.  On Pymo the test of the complex functions takes about 25 minutes on three cores (`python3 tests/test_complex.py --first` runs one case per function in 40 seconds); on Rustimo about a minute.

| suite | runs on | what it checks |
|:--|:--|:--|
| `tests/test_spec.py` | Pymo, Rustimo, Cimo, Compimo | the test obligations of the specification: codes and classes against models in Python, sets, mappings, certificates, quantifiers, the decision core, settings and exit statuses, traces, the symbol codes of a release |
| `tests/test_layers.py` | Pymo | notations, doc 1 / doc 2, translations and round trips, the checker, Char/String, order, quantifiers, analysis |
| `tests/test_algebra.py` | Pymo, Rustimo | ℤ[i] and ℚ[i] arithmetic, the Cayley–Dickson tower, lazy ℝ[i], function spaces |
| `tests/test_axioms.py` | Pymo, Rustimo | the laws of [§11](#11-the-axioms-of-qi-complete-in-every-sense-a-computable-system-can-be): adder, subtractor, sign automaton, Re/Im, division, gcd, canonical form, field and meadow laws — evaluated in the language |
| `tests/test_classes.py` | Pymo, Rustimo | the declarations of [§7](#7-classes-every-symbol-is-declared-first): the lattice of 137 classes against a model written from §7 (all 18 769 pairs), 119 160 probes of every overload set and generic declaration and 5 868 of the human operators, whose messages must be those all the cores printed (`tests/classes.golden.json`, written by `--bless` only if they agree) |
| `tests/test_lists.py` | Pymo, Rustimo | `lib/lists.imo` against Python oracles: folds, scans, searching, stable sorting, subsequences, permutations, combinations (350 checks; written as human-notation programs by `tests/langtest.py`) |
| `tests/test_strings.py` | Pymo, Rustimo | `lib/strings.imo`: character classes and case against Python's tables, splitting, searching, padding, bases, Roman numerals, edit distance (767 checks) |
| `tests/test_dict.py` | Pymo, Rustimo | `lib/dict.imo` against Python's dict, set, Counter, heapq and deque on random sequences of operations (1357 checks) |
| `tests/test_calendar.py` | Pymo (a sample), Rustimo | `lib/calendar.imo` against Python's `datetime` and `calendar`: day numbers, weekdays, the ISO calendar, Easter, date strings (900 checks) |
| `tests/test_graph.py` | Pymo (a sample), Rustimo | `lib/graph.imo` against Python implementations of the same algorithms on random graphs (444 checks) |
| `tests/test_stats.py` | Pymo (a sample), Rustimo | `lib/stats.imo` against Python's `fractions` and `statistics` on random lists (640 checks) |
| `tests/test_geom.py` | Pymo (a sample), Rustimo | `lib/geom.imo` against Python implementations with fractions, degenerate cases included (977 checks) |
| `tests/test_regex.py` | Pymo (a sample), Rustimo | `lib/regex.imo` against Python's `re` (full matches) and brute-force definitions (longest matches) on random patterns (496 checks) |
| `tests/test_encode.py` | Pymo (a sample), Rustimo | `lib/encode.imo` against Python's `base64`, `binascii`, `urllib.parse` and `zlib` and the textbook algorithms, invalid inputs included (1457 checks) |
| `tests/test_prng.py` | Pymo (a sample), Rustimo | `lib/prng.imo` against models in Python and known answers (195 checks) |
| `tests/test_combin.py` | Pymo (a sample), Rustimo | `lib/combin.imo` against `math.comb`, inclusion–exclusion, brute force over permutations and words, and restricted growth strings (575 checks) |
| `tests/test_theory.py` | Pymo (a sample), Rustimo | the theories of [`docs/lib-theory.md`](docs/lib-theory.md): the embedded theorems of the 23 packages, the mechanism of packages and their conflicts, curated statements with their exact verdicts, and random statements against exact Python oracles (truth tables, dictionary polynomials, Fractions, Fourier–Motzkin, principal minors, case-by-case expansion of abs/min/max, free reduction, vertices of the simplex, frozensets, finite topological spaces, linear forms) (1945 checks) |
| `tests/test_library.py` | Pymo, Rustimo | the library of [§14](#14-standard-library-reference) against exact Python references |
| `tests/test_output.py` | Pymo | `main`, the printer, the three output notations and their round trips |
| `tests/test_prove.py` | Pymo, Rustimo | predicates on ℝ[i]: every answer against the mathematical truth, undetermined instead of a guess, the all-binary program, the one-system laws |
| `tests/test_predicates.py` | Pymo | statements: free parameters, the class `Prop`, quotation, the coercions `prop` and `decide`, the printer in hum, spec and bin |
| `tests/test_params.py` | Pymo | declarations: `sym`, `unknown`, the embedded declaration, the static errors *name mismatch* and *name occupied*, the symbols x‹D› in spec and bin |
| `tests/test_sets.py` | Pymo | definition sets: set-builders and written-out sets, the operations, membership as a statement, one class of elements, the errors, printed sets read back in hum, spec and bin |
| `tests/test_solve.py` | Pymo, Rustimo | the simplifier: simplest forms for ℂ, ℝ, ℚ(i), ℚ, ℤ[i], ℤ, ℕ, several free parameters, `conj`/`re`/`im` splitting, hand-checked answers and a randomized comparison with exact arithmetic |
| `tests/test_poly.py` | Pymo, Rustimo | polynomials: ring operations, gcd, resultants, discriminants, Sturm sequences, isolated real roots, rational roots, factorisation over ℚ, interpolation |
| `tests/test_numtheory.py` | Pymo, Rustimo | number theory against independent Python computations (primes up to 3·10²⁴, factoring, congruences, arithmetic functions, partitions, Gaussian primes) |
| `tests/test_group.py` | Pymo, Rustimo | permutations and finite groups against brute force (closures, cosets, conjugacy classes, Sylow subgroups, subgroup lattices, isomorphism, Burnside) |
| `tests/test_linalg.py` | Pymo, Rustimo | exact linear algebra on random real and Gaussian matrices against independent fraction arithmetic (the four Penrose equations for `pinv`, P A = L U …) |
| `tests/test_complex.py` | Pymo, Rustimo | 396 cases of the complex functions at element N = 14–24 against `math`, `cmath` and series references (the contract: error ≤ 2⁻ᴺ) |
| `tests/test_ring.py` | Pymo, Rustimo | ℤ/n, ideals, quotient rings, multivariate arithmetic, the division algorithm and Gröbner bases against a dictionary-based reference |
| `tests/test_field.py` | Pymo, Rustimo | GF(p)[x], factorisation, GF(pⁿ), number fields and algebraic numbers against trial division, polynomial arithmetic and numerical roots |
| `tests/test_galois.py` | Pymo, Rustimo | Galois groups of 32 polynomials (names, orders, cycle types, subgroup lattice), unit groups, cyclotomic factors, Frobenius patterns |
| `tests/test_codec.py` | Pymo, Rustimo | one code read as an element of several sets: `110101` as 1 − 6i, (1, −6), −1/6; pairs of integers as Gaussian integers; strings as numbers; the pair of strings as one 658-digit binary string |
| `tests/test_readme.py` | Pymo | the numbers and messages written *by hand* in this README (everything else here is generated by running the code) |

Their output at the time this README was generated:

```text
{{TESTLOG}}
```

Exactness is the point: every comparison is between **exact rationals** (Python `Fraction`) and the language's own fractions, or between two exact trees.  Floating point appears only as an independent check of a few expected answers (`math.sin`, `math.cos`, `math.pi`), never as the thing being tested.

### 16.4 Cost

Pymo's evaluator compiles lambda terms to Python; it is meant to be clear, not fast (about 10 µs per step on one digit).  Arithmetic does not reduce fractions as it goes, so sizes grow with N.

{{TIMES}}

### 16.5 The four implementations and the shared test suite

The repository has three kinds of content ([§2.1](#21-three-interpreters-and-a-compiler)): the specification, which defines the language; the `.imo` files, the system documents, the documentation and the test suite, which are **shared**; and the four **parallel** implementations `pymo/`, `rustimo/`, `cimo/` and `compimo/`.  Rustimo and Cimo have a module for each module of Pymo, the same stages in the same order ([§16.1](#161-pipeline)), and Compimo uses the front end of Rustimo.  Where two implementations print different output, at least one of them is wrong, and the specification says which.  Everything that is data is shared, not copied: doc 1, doc 2 and `lib/*.imo` are read by Pymo at run time and compiled into the other executables at build time (`rustimo/src/data.rs`, `cimo/gen_data.sh`), so there is one standard library.

| Pymo (Python, `pymo/`) | Rustimo (Rust, `rustimo/src/`) | Cimo (C, `cimo/src/`) | role |
|:--|:--|:--|:--|
| `base_b.py` | `base.rs`, `bigint.rs` | `util.c` | digit arithmetic of base i − 1, and the text of numbers in messages |
| `syntax.py` | `syntax.rs` | `syntax.c` | spec lexer and parser, terms, pretty-printer, erasure to de Bruijn terms |
| `layers.py` | `layers.rs` | `layers.c` | binary lexer, doc 1, spec ↔ bin, file sections |
| `hum.py` | `hum.rs` | `hum.c` | doc 2, human lexer and Pratt parser |
| `classes.py` | `classes.rs` | `classes.c` | the checker of the declarations: overload sets, embeddings, joins, statements |
| `quote.py` | `quote.rs` | `quote.c` | statements as codes and the table of definitions |
| `imo_core.py` | `core.rs` | `core.c` | the evaluator: Pymo emits Python source; Rustimo and Cimo run flat-closure code on an explicit stack; closed sub-terms are floated out in all three.  Compimo replaces this stage by a translation to C (`compimo/src/`, run-time system in `compimo/rt/`) |
| `imo.py` | `program.rs` | `program.c` | loader: notations → statements → checker → evaluator |
| `output.py` | `output.rs` | `output.c` | the printer, `main` and the output notations |
| `settings.py`, `i1.py` | `settings.rs`, `main.rs` | `settings.c`, `main.c` | the settings of a run, the command line |

**Conformance.**  `python3 tests/conformance/run.py` runs the same command lines on any of the implementations (`--impl pymo|rustimo|cimo|compimo|all`) and compares the standard output, the exit status and the messages on the error stream, byte for byte, with `tests/conformance/expected.json`.  The expected outputs are the bytes **on which all of them agree**: `--bless` runs them all and records a case only if they print the same; a case on which they differ is listed and not recorded.  {{CONFORMANCE}}

**Native `.imo` tests, with no Python.**  The checks also exist as `.imo` programs that all four implementations run directly.  `tests/imo/full/` (72 files, 9831 checks) and `tests/imo/small/` (33 files, 4057 checks: the sample that Pymo can afford) are
programs in the human notation that **check themselves**: `./i1 --impl compimo run tests/imo/full/encode-01.hum.imo` prints `PASS 150`, or `FAIL` and the labels of the checks that failed.  The expected values in them were computed once, by the independent Python oracles of the suites
(`LANGTEST_EMIT=tests/imo/full python3 tests/test_encode.py --core rustimo` writes the files of one suite), so that running the files needs nothing but a core.  `tests/run_imo.sh [--impl NAME,NAME] [--set full|small]` runs them, and
`tests/conformance/run.sh [--impl NAME,NAME] [--fast|--slow]` runs the conformance cases against the plain files of `tests/conformance/expected/` (`run.py --bless` and `run.py --export` write them from `expected.json`).  Both are POSIX shell scripts and run on
Pymo, Rustimo, Cimo and Compimo.

**What is not parallel.**  The scripts that write the generated shared files (`pymo/mk*.py`, `pymo/numeral.py`, `pymo/setauthor.py`) exist once, in Python, because they import the modules of Pymo; the others only read what they write.  Rustimo, Cimo and Compimo write traces of a run (`--trace`) and Pymo reads them.  And the implementations differ in speed, in memory and in the text of a crash of the host (a Python traceback, a `rustimo: ...` line); all exit with status 1.

{{HSTIMES}}

---

## 17. Status, limits and roadmap

### 17.1 What is implemented and tested  ✅

* **The foundation of the specification**: codes and their positions; the representation classes with their functors; finite sets, pure sets, finite mappings, sets given by a statement, naive sets; guards, certificates and the three operators `?`, `!?`, `!`; the three answers and the searches with a budget; class and data declarations; quantifiers over the elements of a set; reals with a modulus; structures, axiom systems and their certificates; the settings, traces and exit statuses of a run ([`docs/foundation.md`](docs/foundation.md), [`docs/spec/i-1-spec.pdf`](docs/spec/i-1-spec.pdf)).
* Base-(i−1) numerals; exact ℤ[i] addition and subtraction by serial transducers with generated carry tables (exhaustively checked), multiplication, linear-time Re / Im / conjugation, the sign automaton; the field ℚ[i] with total division (`⊞ ⊟ ⊠ ⊖ ∗ ÷ ≐`, x ÷ 0 = 0); the order on ℚ.
* The axioms of ℚ[i] audited ([§11](#11-the-axioms-of-qi-complete-in-every-sense-a-computable-system-can-be)): exact division, gcd, division with remainder, the canonical form `⊜`, Gaussian Euclid — every law evaluated in the language.
* The three notations, doc 1 (append-only), doc 2, exact `spec ↔ bin` round trips, `hum → spec` with overload resolution and coercion insertion, mixed-notation files, local symbol tables; Char and String literals keep their class in bin.
* The checker of the declarations: subset facts, equations between classes, embeddings, overload sets, declarations for all sets `α β γ`, mandatory binder sets.
* Lazy ℝ[i], the exact series driver `Σ`, `π`, `e`, `π + e·i`, `exp`, `sin`, `cos`, `√`, `log`, `atan`, `sinh`, `cosh`, `tan`, `tanh`, derivative and integral streams.
* The Cayley–Dickson tower with lifting and no reduction, over ℚ[i], over lazy ℝ[i], over function spaces; quaternion, octonion and sedenion behaviour.
* Function spaces `𝔉`, inner products, standard basis; `Char`, `String`; bounded quantifiers; lists, sorting, digit-wise operations, linear algebra, sets ([§14](#14-standard-library-reference)).
* Programs with `main`; output as text or as a normal-form term in bin, spec or hum, with `--out` / `@out` and the notation of `main` as default ([§12](#12-programs-main-and-the-output-notations)).
* Predicates ([§13](#13-predicates-relations-simplified-to-their-simplest-form)): free parameters, the class `Prop`, the simplifier `lib/solve.imo` (simplest forms for one free parameter over ℂ, ℝ, ℚ(i), ℚ, ℤ[i], ℤ, ℕ; linear systems, sums of squares and conjugation splitting for several), printed in all three notations.
* Sets given by a statement, `{x in D | φ}`, and written-out sets, with their operations and membership, as values of the class `Cls(D)` (`lib/sets.imo`, [§13.1](#131-free-parameters-statements-simplest-forms)).
* The mathematical library of [§14.1](#141-the-mathematical-library-by-area): complex functions, linear algebra, polynomials, number theory, groups, rings with Gröbner bases, finite and number fields, Galois groups of polynomials of degree ≤ 4.
* The prover: relations on ℝ[i] decided from definitions — expansion, ring normal form, isomorphism of series, exponential and root rules, certified discs, the logic of three answers — run inside the language on numeric codes ([§13](#13-predicates-relations-simplified-to-their-simplest-form)); truth values as the numbers 1 and 0, and one overload family `+ or max ∪`.

### 17.2 Limits you should know about  ⚠️

| Area | Limit |
|:--|:--|
| **Trusted prelude** | The bodies of `lib/` are not checked and its declarations are assertions backed by tests, not proofs.  User code is fully checked *against* them. |
| **Reals** | A plain stream carries no modulus: "this stream converges" is the author's obligation, and results that depend on it are not certified.  A number made with `limit_with` has one.  Relations on ℝ / ℝ[i] are decided by logic from the definitions, and some are **undetermined** (no rule applies yet). |
| **Predicates on ℝ[i]** | Sound but incomplete — necessarily so ([§13.4](#134-true-false--or-undetermined-never-a-guess)).  No rule yet for logarithms, square factors under `√`, `tan`, pointwise division, derivatives and integrals; no general induction over the streams of a program.  An undetermined answer can take most of a minute. |
| **Fractions** | Arithmetic does not reduce fractions as it goes (the canonical form `⊜` is available and used for output), so stream elements grow quickly. |
| **Partial operations** | None on ℚ[i]: `÷`, `div`, `mod` are total (x ÷ 0 = 0).  A function declared on a set has no value outside it, and a finite mapping has none outside its domain.  `ℓ` of an infinite list diverges, as does printing an infinite `String`; `--steps` and `--timeout` bound a run. |
| **Human notation** | A well-defined subset: no mixfix operators, sub/superscripts or pattern syntax; one infix `-` and one prefix `-`; `x in S` as an expression states where x is taken from and is an error if it is not there; the Boolean question is `member(x, S)`. |
| **Quantifiers** | `forall` and `exists` range over lists, finite sets and sets given by a statement.  Over the number sets they are decided when the relations are polynomial or linear in the cases of [§13.1](#131-free-parameters-statements-simplest-forms); otherwise a search with a budget answers *true* or *undetermined* for `exists` and *false* or *undetermined* for `forall`. |
| **Binary notation** | Bin is the axiomic layer, but the reader expands numerals into applications of the prelude symbols `⊗ ∷ ⊤ ⊥ ⊘`, so a bin program is meaningful only together with doc 1 (and its own `.sbl`), and there is no bin-level comment. |
| **Names** | One global namespace; redefinition is an error; no modules.  Names may not contain `0`, `1`, `.` or quotes (spec). |
| **Characters** | Strings are code points, no normalisation; encodings are functions (`lib/encode.imo`). |
| **Performance** | Pymo (Python): about 10 µs per digit step; very deep recursion on long numerals (the process uses a large-stack thread).  Rustimo and Cimo ([§16.5](#165-the-four-implementations-and-the-shared-test-suite)) run the same programs many times faster and start in a fraction of a second. |
| **Not proved** | The lemmas of `docs/axioms.md` and the propositions of the specification are proved on paper and tested; there is no machine-checked proof. |

### 17.3 Roadmap  🛠

1. **More rules for the prover**: logarithms (recognise the log series, factor the argument, log x = Σ eₚ log p), square factors under `√`, statements about ℕ by induction.
2. **Full elimination of integer quantifiers** (Cooper's algorithm for every linear statement about ℤ).
3. **Human notation**: mixfix and subscript notation driven from doc 2; set-builders with several names.
4. **Self-contained bin**: a `.sbl` header embedded in `.bin.imo` files; a compact header-less bin form.
5. **Checking the prelude**: a second implementation of the kernel in which the declarations are *theorems*.
6. **Fractions** reduced lazily when they grow.

---

## 18. Extending the language

**A new notion with a spec symbol** (say a function `abs2 ∶ ℚ[i] → ℚ[i]` for z·z̄):

1. Add to a prelude file (append to a *later* file, or a new file listed last in `lib/MANIFEST`, so existing doc 1 codes do not move):
   ```text
   abs2 ∶ ℚ[i] → ℚ[i]
   abs2 ξ ≔ (⊠ ξ (∗ ξ))
   ```
2. `python3 pymo/mkdoc1.py` — gives every new symbol the next free code in doc 1.
3. `python3 pymo/mkbin.py` — regenerates `lib/prelude.bin.imo` and the example `.bin.imo` files.
4. Add the human spelling to doc 2: `abs2 := abs2 ; value` (or an overload set with `|`).
5. `python3 pymo/mkref.py` — refreshes the generated tables; `python3 pymo/mkreadme.py` rebuilds this README.
6. Add a test next to the existing ones and run the suites.

Doc 1 is **append-only**: `pymo/mkdoc1.py` keeps every existing code and gives new symbols the next free codes, so a binary program written today keeps its meaning tomorrow.  If the new symbol is something the prover should dispatch on, add it to `pymo/mkprove.py` and run it (the codes in `lib/prove.imo` are generated from doc 1).  A new proof rule is described in [`docs/prove.md`](docs/prove.md) §6.  Doc 1 still holds the codes of the retired symbols `reduce` and `reduce′`: a released code is never reassigned, so they stay allocated and unused.

**A new notion with only a human symbol**: add one line to `docs/doc2.sbl` whose right-hand side is a bin numeral or bin symbol (`half := 0.1 ; literal` would not be valid — a literal's right-hand side must be a bin *numeral*, e.g. `i := 11`).

**A user program** needs none of this: write `x.hum.imo` (or `.imo`), declare, define, run `i1.py`.  For example `examples/norm.hum.imo`:

```text
{{FILE:examples/norm.hum.imo}}```

```text
$ python3 pymo/i1.py eval examples/norm.hum.imo v
{{RUNOUT:eval examples/norm.hum.imo v}}
```

---

## 19. FAQ

**Is `\RR` a type?**  No.  It is the field of real numbers, and `x in \RR` says that x is one of its elements.  What the language knows about x are facts about that field: x² = 6 has two solutions, x² + 1 = 0 has none, every non-empty bounded set has a least upper bound.  A type would tell how x is stored and which functions may be applied to it.  Here a value is represented by a code, and the set is a statement about what the code stands for, which can be true, false or not decided yet ([`docs/foundation.md`](docs/foundation.md)).

**Why is "not equal" written `/=`, when other languages write `!=`?**  Because there are two questions.  `a == b` asks whether two elements are equal in their set, and `/=` is its negation.  `a != b` asserts that the two *codes* are the same string, a stronger statement.  If the integers are identified modulo 5 by an equivalence relation, then 1 == 6 is true and 1 != 6 is false: they are the same element with two different codes.

**Why base i − 1?**  It writes every Gaussian integer as a finite string over {0, 1} without a sign or a pair of parts, so "a number" and "a list of bits" are the same thing, and `i` is simply `11`.

**Why is `i` not defined?**  It does not need a definition: it is a numeral.  The digit string `11` has value 1·b + 1·b⁰ = (i − 1) + 1 = **i**.  Doc 2's `i := 11` merely gives that numeral a human spelling.

**Is equality of reals decidable?**  Not in general — no system can decide it.  On ℚ[i] `==` is evaluated and always answers.  On ℝ / ℝ[i] `==` is a predicate decided by logic from the definitions: it proves what its rules prove, refutes what certified bounds refute, and answers *undetermined* otherwise, never a guess ([§13](#13-predicates-relations-simplified-to-their-simplest-form)).

**Why is `x / 0` equal to 0?**  So that every term denotes something and `==` stays an equivalence: with "undefined" fractions 0/0 was equal to 1 and to 2.  This is the *meadow* convention (Bergstra and Tucker); every field law still holds where the field has an answer ([§11](#11-the-axioms-of-qi-complete-in-every-sense-a-computable-system-can-be)).

**Is `true + true` really `true`?**  Yes: on truth values `+` is *or* (the Boolean semiring), and `iverson(true) + iverson(true)` is 2.  Next to a number a truth value is the number 1 or 0, so `1 + true` is 2 ([§13.5](#135-one-system)).

**Do I need `main`?**  Only to run a file as a program.  A file without `main` is a library; `i1.py eval FILE NAME` still evaluates any symbol ([§12](#12-programs-main-and-the-output-notations)).

**What does "never reduces dimensions" mean precisely?**  Values only move *up* the Cayley–Dickson tower, by the inclusion a ↦ (a, 0); no operation maps (a, 0) back to a; zeros and results keep the depth they were built with; and no value is narrowed to a smaller set unless the program says so.

**Why three notations?**  Binary is what the language *is* (the axiomic layer), unicode is what the standard library is written in (precise and compact), and the human layer is what people write.  Keeping them in separate files — and the translators mechanical — means a notation can be extended without touching the semantics.

**Can I write programs only in binary?**  Yes: `lib/prelude.bin.imo` + `examples/target.bin.imo` + `examples/target.sbl` is exactly that, and the test-suite runs it.  Writing it by hand is not recommended; write human or spec and let `i1.py translate … --to bin` produce it.

**Is it Turing complete?**  The evaluator is a pure lambda calculus with recursive definitions, so the *evaluation core* is; the checker restricts which programs are accepted but does not forbid recursion.

**Why four implementations?**  Because a language that has one implementation is defined by its bugs.  Pymo (Python), Rustimo (Rust), Cimo (C) and Compimo (the compiler) are written to one specification and run against the same tests.  When they disagree, at least one of them is wrong, and the specification says which.  Everything that is shared is plain data (`.imo` files, doc 1, doc 2): each implementation only reads it and evaluates lambda terms.  Pymo needs no compiler and is the easiest to read; the others are many times faster.

**Is i-1 interpreted or compiled?**  Both.  Pymo, Rustimo and Cimo read a program, check it and evaluate it each time it runs ([§9](#9-evaluation-model)).  Compimo translates it to C and compiles it ([§2.2](#22-compimo-the-compiler)).

**Which one do I use?**  Any; `i1 --impl pymo|rustimo|cimo|compimo|all` chooses ([§2.1](#21-three-interpreters-and-a-compiler)).  When you change the language, change the shared files (`lib/`, the documents, the tests) and then the implementations until all of them pass `python3 tests/test_spec.py` and `python3 tests/conformance/run.py`.

---

## 20. Glossary

| Term | Meaning |
|:--|:--|
| **bin sbl** | a symbol of the binary notation: `.B.` with B a bit string |
| **spec sbl** | a symbol of the specific (unicode) notation |
| **hum sbl** | a symbol of the human notation |
| **numeral** | a bit string (optionally with one radix point) read in base i − 1; denotes an element of ℚ[i] |
| **class** | a set of mathematics together with the representation of its elements by codes: `ℕ`, `ℚ[i]`, or a constructor applied to classes (`𝔏 𝕮`, `A → B`).  It is not a data type |
| **code** | the string of digits 0 and 1 that represents a value |
| **value / position of a code** | the Gaussian integer that the string denotes in base i − 1 / its place in the list of all strings, the string read in base 2 |
| **label, guard** | the set a value was declared in together with a condition for its elements; the condition |
| **certified** | every condition on the way to the value was established, not merely left undecided |
| **verdict** | one of the three answers true, false, undetermined |
| **budget** | the bound of a search, a position in the list of all codes (`within 500`) |
| **overload set** | several declarations of one symbol (or several symbols behind one human symbol) |
| **coercion** | a declared function, inserted automatically, that embeds the elements of one set in a larger one (`⇡`, `↑`) |
| **prelude** | the standard library in `lib/`, loaded trusted |
| **Pymo / Rustimo / Cimo / Compimo** | the implementations of i-1: three interpreters, in Python (`pymo/`), Rust (`rustimo/`) and C (`cimo/`), and the compiler (`compimo/`) ([§2.1](#21-three-interpreters-and-a-compiler)) |
| **conformance** | the property that an implementation prints, for every case of `tests/conformance`, the output on which all of them agree ([§16.5](#165-the-four-implementations-and-the-shared-test-suite)) |
| **local table** | a `.sbl` file giving codes to the symbols a bin program introduces itself |
| **stream / approximant** | an infinite list / its N-th element: an exact ℚ[i] element that approximates a real or complex number |
| **tree / depth** | a Cayley–Dickson value: a leaf, or a node (a, b) of two trees; depth 0 for a leaf |
| **algebra record** | `⌘ add mul neg conj zero one`: the operations of an algebra over some class |
| **trusted** | loaded without checking definition bodies; declarations are accepted as signatures |
| **meadow** | a field with a total inverse, 0⁻¹ = 0; ℚ[i] with x ÷ 0 = 0 |
| **canonical form** | `⊜ x` = z/m with m the least natural number such that m·x ∈ ℤ[i]; equal values have identical canonical forms |
| **main** | the entry point of a program, and the only evaluator: printing `main` is its evaluation; the set it is declared in decides how it is printed |
| **output notation** | the notation a value is printed in: `--out`, else `@out`, else the notation of `main` |
| **predicate** | a function whose value is true, false or undetermined: the relations, the connectives, any function declared with codomain `Bool` or `Prop`; a relation is simplified to its simplest form whenever it is evaluated, output included |
| **simplest form** | the value a predicate is simplified to: `true`, `false`, or the simplest equivalent statement (for one free parameter its solution set) |
| **quotation** | a term written as data made of numbers, symbols named by their doc 1 codes, so that the prover can inspect it |
| **atom** | an element of ℝ[i] that the ring normal form treats as an unknown (a series, a root, an exponential) |
| **certified disc** | a centre and a radius proved to contain the value of a series |
| **⍰ (undetermined)** | the third answer to a statement, written as a truth value; absorbs what it is applied to, and is reported, never printed as true or false |
| **iverson / supp** | the maps 𝔹 → ℕ (⊤ ↦ 1, ⊥ ↦ 0) and ℕ → 𝔹 (n ↦ n ≠ 0) that make truth values and numbers one system |

---

## 21. Repository layout

```text
{{TREE}}
```

---

## 22. License

i-1 is under the **i-1 License** ([`LICENSE`](LICENSE), `SPDX-License-Identifier: LicenseRef-i-1-1.0`): a source-available license with a free
non-commercial track and a paid commercial track.

| | non-commercial use | commercial use |
|:--|:--|:--|
| how | free; nobody needs to ask | request a license by email to **yinhao.wang@outlook.com** ([`COMMERCIAL.md`](COMMERCIAL.md)) |
| price | free | paid, as agreed in writing |
| attribution | required, cannot be waived | waived for the licensee's own products and services |
| copyleft | strong: what you convey of i-1 or of a derivative is conveyed under the same license, with its source | strong, unchanged |

Commercial means: in or for a product or service offered for a fee, use by or for a for-profit organization in its business, use that produces
revenue.  Teaching, study, openly published research and the non-commercial tasks of schools, charities and public bodies are not.  A program
written in the i-1 language is covered only if it is distributed together with the Software or a part of it (for example the standard library);
a program distributed alone, and the text it prints, are not.  Contributions to the author carry the right to license them commercially
(section 6).  Because it restricts use to non-commercial purposes, this is **not** an OSI-approved open-source license; the source is open to
read, use, change and share for non-commercial purposes under the terms above.  The license text is the only thing that binds; this section is a summary.
