# Predicates: every relation is simplified to its simplest form

*Design specification (the implementation follows it; sections marked **contract** are interfaces between parts).*

## 1. Principle

A **predicate** is a function whose value is **true**, **false** or **undetermined**.  The relations (`== != lt leq gt geq`), the
connectives (`and or not implies iff`) and every function a program declares with the codomain `Bool` or `Prop` are predicates.

Nothing has to be asked for.  The output of the system is exactly the evaluated function or value, and a relation is **simplified to
its simplest form whenever it is evaluated** — by a call for its value, by `main`, by any request for output — recursively, with
operations on base-(i−1) numbers, until it cannot be simplified further.  The simplest forms include `true` and `false`:

* if the relation holds for every value of its free parameters (a tautology) its value is **`true`**;
* if it holds for none (a contradiction) its value is **`false`**;
* otherwise its value is **undetermined**: neither answer is justified (the relation depends on its free parameters, or no rule of the
  prover decides it), and what is returned is the **simplest equivalent statement** — for one free parameter, its solution set written
  out.  Where a Boolean is required (`decide`, §3) an undetermined predicate is the third truth value ⍰.

A relation between closed elements of ℚ[i] needs no simplifier: it is decided by evaluation (`docs/axioms.md`).  A relation that
involves ℝ[i] ∖ ℚ[i] (series, exp, π …) or a free parameter is simplified by logic, from the definitions.  There is no operator that asks for
the simplification (an earlier `reduce` was removed: a program that writes it gets "undeclared symbol reduce"), because evaluating a
relation already simplifies it.

```text
x in \RR := sym "x"
z in \CC := sym "z"
y in \CC := sym "y"
main in List(Prop) := [x^2 gt 7 and x^3 lt 27,  z * conj(z) + 1 == 0,  x^2 + 1 == 0,  y^2 + 1 == 0]

[x lt -sqrt(7) or (sqrt(7) lt x and x lt 3), false, false, y == -i or y == i]
```

## 2. Declarations: free parameters and placeholders

Every declaration of a program needs a **definition**.  A name whose value is not a constant, or is not known yet, says so in its
definition (specification: `docs/spec/i-1-spec.pdf`, §13.1, Axioms A22(d) and A31):

| human | spec | meaning |
|:--|:--|:--|
| `x in \RR := sym "x"` | `x ∶ ℝ`, `x ≔ (sym "x")` | **independent declaration**: x is a **free parameter** of the project, an arbitrary element of ℝ |
| `[{(sym "x") in \RR, …}] φ` | the symbols `x‹ℝ›`, … | **embedded declaration**: x is a free parameter in the statement φ, and nowhere else |
| `x in \RR := unknown "x"` | `x ∶ ℝ`, `x ≔ (unknown "x")` | **placeholder**: the program compiles; whatever demands x ends the run with `x unknown` |
| `x in \RR` | `x ∶ ℝ` | an error: *x is declared and never defined* |

```text
x in \RR := sym "x"
main in List(Prop) := [x^2 == 6,  [{(sym "x") in \QQ}] x^2 == 6,  [{(sym "a") in \RR, (sym "b") in \RR}] a + b == 3 and a - b == 1]

[x == -sqrt(6) or x == sqrt(6), false, a == 2 and b == 1]
```

**`sym` and formal names.**  `sym ∶ 𝕊 → Param` makes a string a **formal name**, a value of the class `Param`; it is `(z ↦ ((? z) in Param))`, the
identity on codes (`lib/param.imo`).  `Param` is not `String`, and no coercion joins them.  A formal name **ascribed to a class** is converted to
a **symbol**, σ(x, D): that is what the definition `x in D := sym "x"` does, and what `(sym "x") in D` does anywhere in a term.  The symbol is
the free parameter; it has no value, and a name bound to `Param` itself (`n in Param := sym "anything"`) is an ordinary constant, printed as
the identifier it spells.

* **The string is the literal of the declared name.**  A different or a computed argument of `sym` or `unknown` is the error
  *name mismatch*.  (`f "text"` is `f("text")`: a name in front of a string literal is applied to it.)
* **An independent declaration occupies its name.**  A second definition of the name, before or after it, is the error *name occupied*.
  It always states its domain; `x in Code := sym "x"` is the universal one.
* **An embedded declaration registers nothing.**  It reaches as far to the right as a λ does, and stands in front of a statement (a term of class Prop or
  Bool) or a set (§7).  Over a name that is occupied it is a *specification*: `[{(sym "x") in \QQ}] φ` narrows a registered real x to ℚ inside φ; over a
  name the program defines as a constant it hides the constant inside φ.  In both cases the domain must be contained in the class of the
  name (by subclass facts, or by the embedding ℚ → ℝ), else the error is *name occupied*.  The names of the prelude are not
  occupied: `[{(sym "exp") in \RR}] exp == 1` is about a number called exp.  (An *independent* declaration cannot take such a name: it would be its second
  definition.)
* **A domain may be left out in an embedded declaration only**: `[{sym "x"}] φ` has the domain `Code`, the raw codes.  A code is read in base i−1, so the
  values of `Code` are the Gaussian integers, and a statement over it may look strange (`[{sym "x"}] x^2 == -1` is `x == -i or x == i`).
* **Two symbols are the same when name and domain are.**  The embedded x over ℝ is the registered x, if x is registered over ℝ.  In spec and bin
  every other embedded symbol is written with its domain, `x‹ℚ›`, and `translate` declares it in front of the statement that uses it; in hum
  it prints as `x`.
* A λ over an occupied name is no error: it binds a variable.
* `unknown ∶ 𝕊 → α` may stand anywhere in the definition of its name, as an exit for a case that shall not occur:
  `f(n) in \NN -> \NN := if(n == 0, unknown "f", n)`.  The message goes to the standard error and the exit status is 1.  A placeholder is
  not a free parameter, and it has nothing to do with the verdict *undetermined*.

The class of a free parameter is its domain:

| hum | spec | domain | code k |
|:--|:--|:--|:--|
| `\CC`, `\R` | `ℝ[i]` | ℂ | 0 |
| `\RR` | `ℝ` | ℝ | 1 |
| `\Q` | `ℚ[i]` | ℚ(i) | 2 |
| `\QQ` | `ℚ` | ℚ | 3 |
| `\Z`, `Code` | `ℤ[i]`, `Code` | ℤ[i] | 4 |
| `\ZZ` | `ℤ` | ℤ | 5 |
| `\NN` | `ℕ` | ℕ | 6 |

A free parameter has no value: a definition may mention it (it is expanded when a predicate uses it), but demanding it as a number is an
error — a static one for `main` (*its value needs the free parameter x*), a run-time one for `eval`.  A variable bound by an outer λ
(`p(x) in \RR -> Bool := …`) is treated as a free parameter of its class inside the predicate.

* The class of a free parameter must be one of the seven number classes, or a class declared below one of them (`(⊆ Foo ℕ)`); its
  domain is the first of ℕ ℤ ℚ ℤ[i] ℚ[i] ℝ ℝ[i] that contains it.  Any other class is an error: *a free parameter ranges over a number
  class …*.  (The specification allows every class; this is the limit of the present simplifier.)  A free parameter has one class.
* Free parameters are written in codes as their symbol codes: program-local codes, numbered in **declaration order** (so a solution
  lists `x` before `y` when `x` is declared first), and the table of definitions holds `(code of x, ⌜𝔲 k⌝)` for every free parameter a
  statement mentions.  The local codes are assigned when the program is checked — the free parameters first, then the program's other
  symbols, each in declaration order — so a program re-spelled by `translate --to spec` names its symbols by the same numbers
  (a bin program carries its codes in its local table).
* A definition whose value needs a free parameter (`q in \ZZ := n + 1`) is fine; it is quoted as its symbol (with its definition in the
  table) wherever a statement uses it, and demanding it is the error above.

## 3. The class Prop (spec `Ω`)

`Ω` is the class of statements in simplest form, the class of the values of predicates; `𝔹` (true, false) sits inside it through the
canonical coercion 𝔹 → Ω.  A predicate is a function into Ω (or into 𝔹, when its arguments are closed values of ℚ[i]).

* A relation (`== != lt leq gt geq`) whose sides mention a free parameter, or whose sides are elements of ℝ[i] (`≐ᴿ ≺ᴿ …`), has class Ω;
  its value is the simplest form.  A relation between closed ℚ[i] values stays 𝔹 (evaluated).
* `and or not implies iff` with at least one Ω operand: the whole combination is one Ω statement (simplified together).
* Where a 𝔹 is required (a definition declared `Bool`, `if`, `showb`), an Ω becomes a Boolean by **`decide`**: true → ⊤, false → ⊥,
  any other statement → ⍰ (undetermined; the printer reports it).
* `main in Prop := …` (or a list, pair … of Props) prints the statement in the output notation.

The class checker (`pymo/imotypes.py`) makes these precise:

| term | class | example |
|:--|:--|:--|
| a relation on ℝ[i] (`≐ᴿ ≠ᴿ ≺ᴿ ⩽ᴿ ≻ᴿ ⩾ᴿ`) | Ω, a statement | `pi == e`, `x lt 1` (x ∈ ℝ) |
| an application of class 𝔹 or Ω with an argument that mentions a free parameter | Ω, a statement | `n == 1`, `g(n)`, `q == 2` (q needs n) |
| `and or not implies iff` — and `+ * max min`, which are or/and on truth values — with an Ω operand | Ω, **one** statement | `n == 1 and 2 == 2` |
| a closed relation on ℚ[i] | 𝔹, evaluated | `1/3 + 1/6 == 1/2` |
| `prop(b)`, `decide(φ)` | Ω, 𝔹 — the canonical coercions 𝔹 → Ω and Ω → 𝔹 | |

* **Overload resolution prefers Ω.**  `prop` costs 1 and `decide` (which loses information) costs 2, so where both readings fit —
  `n == 1 and true` — the connective on statements wins (`∧Ω` with `prop(true)`), never `∧` on two Booleans.  Two Booleans stay
  Booleans (`true and false` is `∧`), and `1 + true` is still 2.
* A list or pair literal is made to fit element by element: `[n == 1, false]`, `[false, n == 1]` and `[1 == 1, 2 == 3]` are lists of
  statements where a `List(Prop)` is expected; `pair(n == 1, 3)` is a `Pair(Prop, \NN)`.
* A definition declared `Bool` whose body is a statement holds `decide` of it (`name in Bool := relation` means what it meant before);
  a definition declared `Prop` holds the statement itself.

## 4. Simplest forms

The result is unique for equivalent inputs of the same shape (a normal form), and as simple as the engine can make it:

* **One free parameter x, polynomial relations with ℚ[i] coefficients** — the solution set, written out:
  * equations over ℂ / ℚ(i) / ℤ[i]: `x == a₁ or x == a₂ or …`; disequations: `x != a₁ and …`; points sorted by (Re, Im);
  * over ℝ / ℚ: a union of points and intervals, sorted, adjacent cells merged:
    `x lt a`, `a lt x and x lt b`, `a leq x and x leq b`, `x == a`, `b lt x` …;
  * over ℤ / ℕ: the same with integer bounds (`-3 leq n and n leq 3`), bounds implied by the domain omitted (`n leq 3` for ℕ);
  * the empty set is `false`, everything is `true`.
* **Exact roots**: a root in ℚ(i) is a numeral; a root of a quadratic factor is `u + v*sqrt(d)` (u, v ∈ ℚ(i), d a square-free
  integer, possibly negative — `sqrt(-3)`), or `u + v*sqrt(D)` for a non-real D ∈ ℚ(i); a real root of an irreducible factor p of
  higher degree is `root(p, k)` — the k-th real root of p in increasing order (p written as its coefficient list, lowest degree first).
  Non-real roots of irreducible factors of degree ≥ 3 are not written out: the factor's equation `p(x) == 0` stays.
* **Several free parameters**: conjunctions of linear equations are solved (`x == 2 and y == 1`, or pivot free parameters in terms of free ones);
  sums of squares are decided (`x^2 + y^2 + 1 gt 0` is true, `x^2 + y^2 == 0` is `x == 0 and y == 0`); a complex free parameter z under
  `conj` is split into real and imaginary parts when that decides the relation (`z * conj(z) + 1 == 0` is false).  Anything else
  is left as a relation `P rel c` with P expanded, primitive, leading coefficient positive, and the constant c on the right.
* **No free parameters** (relations on ℝ[i]): proved → `true`, refuted → `false` (rules of `docs/prove.md`); otherwise the relation in
  its normal form.  A part of a larger statement that has no free parameters is decided in the same way, also when it is a name or a predicate applied to closed terms:
  with `r in Prop := sqrt(2)^2 == 2`, `r and x gt 0` is `0 lt x`.
* Connectives: flattened, duplicates removed, `true`/`false` absorbed, complementary literals detected, `not` pushed onto relations
  (`not (x == a)` is `x != a`).

## 5. The simplifier (**contract**)

The simplifier runs **in the language** (`lib/solve.imo`), on codes (`docs/prove.md` §2):

```text
simplify′ ∶ 𝔏 (𝔓 𝔇 𝔔) → 𝔔 → Ω          simplify′ ε φ  =  the simplest form of φ
𝔲 ∶ ℕ → α                             a free parameter of domain k is the entry (code of x, ⌜𝔲 k⌝) of ε
```

* **Input** φ: a code as written by `pymo/quote.py` — relations (`≐ ≠ ≺ ⩽ ≻ ⩾` and `≐ᴿ ≠ᴿ ≺ᴿ ⩽ᴿ ≻ᴿ ⩾ᴿ`), connectives
  (`∧ ∨ ¬ ⇒ ⇔`), arithmetic on ℚ[i] (`⊞ ⊟ ⊠ ⊖ ÷ ^ ∗ ℜ ℑ`) and on ℝ[i] (`⊕ ⊟ᴿ ⊛ ⊖ᴿ ∗ᴿ ÷ᴿ ^ᴿ ⇡ ℜᴿ ℑᴿ`), series and functions
  (`Σ exp sin cos √ log …`), symbols with definitions in ε, free parameters, values `𝔮ⁿ v` (v a ℚ[i] number in a term position, a Boolean
  in a formula position).  The connectives on statements `∧Ω ∨Ω ¬Ω ⇒Ω ⇔Ω` are written as the plain `∧ ∨ ¬ ⇒ ⇔`; the coercions
  `prop` and `decide` are transparent (the code of their argument); a statement passed to a function as a value (a parameter of
  class Ω) is spliced in as its code; a variable bound outside φ whose class is not a number is a free `𝔮ᵛ k` (k beyond φ's own
  binders).  A closed sub-term of a number class that mentions no free parameter is a value `𝔮ⁿ`, computed at run
  time; one that mentions a free parameter is written out (`𝔮ᵃ …`).
* **Output**: a code built only from
  * `𝔮ˢ ᶜ⊤`, `𝔮ˢ ᶜ⊥` (true, false);
  * `∧ ∨ ¬` (binary ∧ and ∨, nested to the right), relations `≐ ≠ ≺ ⩽ ≻ ⩾` (the plain ℚ[i]-level symbols, whatever the domain);
  * terms: `𝔮ⁿ q` with q ∈ ℚ[i] in canonical form `⊜` (never a Boolean), the free parameters' symbol codes, `⊞ ⊟ ⊠ ⊖ ÷ ^ √ ∗ ℜ ℑ`,
    `root` applied to a coefficient list (a list code built with `∷`/`⊘` of `𝔮ⁿ` numbers) and an index, and the codes of closed
    symbols that remain (π, user constants) in residual relations.
* The printer (`pymo/output.py`) spells such a code in hum (reverse doc 2, infix with precedences), and for spec / bin re-reads the
  hum text in the program's context (the class checker chooses `≐` or `≐ᴿ`, inserts `⇡`), so the output reads back.

## 6. Printing a statement (**contract**: the engine's tests use these rules)

A value of class Prop — also inside lists, pairs, streams — is spelled from its code in the **human notation**:

| code | hum | code | hum |
|:--|:--|:--|:--|
| `⊤` / `⊥` (symbol or `𝔮ⁿ` Boolean) | `true` / `false` | `(∨ a b)` | `A or B` (an ∧ directly inside is parenthesised: `(A and B)`) |
| `(∧ a b)` | `A and B` (an ∨ inside is parenthesised) | `(¬ a)` | `not A` |
| `≐ ≠ ≺ ⩽ ≻ ⩾` (and their ᴿ forms) | `== != lt leq gt geq` | `(⊞ a b)` `(⊟ a b)` | `A + B`, `A - B` |
| `(⊠ a b)` `(÷ a b)` | `A*B`, `A/B` | `(⊖ a)` | `-A` |
| `(^ a n)` | `A^N` | `(√ a)` `(∗ a)` `(ℜ a)` `(ℑ a)` | `sqrt(A)` `conj(A)` `re(A)` `im(A)` |
| `(root p k)`, p a list code | `root([c0, c1, …], k)` | `(⇡ a)` | `A` (the embedding is implicit) |
| a free parameter, a program symbol | its own (human) name | any other symbol | its human name (reverse doc 2), `f(A, B)` |

* **Precedences**: or 2, and 3, relations 4, `+ -` 6 (left), `* /` 7 (left), prefix `-` 8, `^` 9 (right), `not` 4, atoms and calls 10.
  An operand is parenthesised when its precedence is lower than required — the left operand of a left-associative operator needs
  its precedence, the right operand of `-` and `/` one more (of `+` and `*` the same), the base of `^` must be atomic.  `-(-3)` is
  written so, never `--3` (`--` starts a comment).
* **Numbers** (`𝔮ⁿ q` in a term position) are spelled by the language's own `showc` (`3`, `-3`, `1/2`, `i`, `-i`, `2*i`,
  `-1/2 + 1/2*i`); a number's precedence is 10 for a non-negative real integer, 8 for a negative real integer, 7 for a real
  fraction or a pure imaginary, 6 when both parts are non-zero.
* **spec and bin**: the hum text is read again in the program's context (free parameters declared) by the human reader and the class
  checker; the resulting spec term (its statement marks dropped, made to fit Ω — `true` is `(prop ⊤)`) is printed, and for bin
  re-spelled through doc 1 (free parameters by their program-local codes).  So every printed statement reads back in its notation.
* A Bool that is undetermined (`decide` of a statement that is neither true nor false) is still reported as undetermined.
* Not spelled (a print error): a residual statement that contains a λ (`sum(1, k in \QQ |-> x / k) gt 0`) or a variable bound
  outside it (a statement about the parameter of a predicate whose body is undecided), whose binder classes the code does not
  carry.

## 7. Definition sets: `{ x in D | φ }` and `{ a, b, … }`

A set over a number class is given by a statement about its members.  Its class is `Cls(D)` (spec `Cls`), "the sets of elements of D"; a set is a value like
any other: it is defined, passed to functions, returned by them, and printed by `main`.

| human | spec | the set of |
|:--|:--|:--|
| `{x in D \| φ}` | `(setb x φ)` | the elements x of D at which φ is true |
| `{a, b, …}`, `{}` | `(enum xs)`, over ℝ and ℝ[i] `(enumᴿ xs)` | the elements written out |
| `union(S, T)` `inter(S, T)` `setminus(S, T)` | `∪ᶜ ∩ᶜ ∖ᶜ` | their union, intersection, difference |
| `compl(S)` | `∁ᶜ` | the elements of D that are not in S |
| `member(a, S)` | `∈ᶜ` | *a statement*, not a set: a is an element of S |

```text
x in \RR := sym "x"
S in Cls(\RR) := {x in \RR | x^2 == 6}
T in Cls(\RR) := {t in \RR | t gt 0}
Root(c) in \QQ -> Cls(\RR) := {u in \RR | u^2 == c}
main in List(Cls(\RR)) := [S, T, inter(S, T), union(Root(1), Root(4)), setminus(T, {1}), compl(T)]

[{-sqrt(6), sqrt(6)}, {t in \RR | 0 lt t}, {sqrt(6)}, {-2, -1, 1, 2}, {t in \RR | (0 lt t and t lt 1) or 1 lt t}, {t in \RR | t leq 0}]
```

* **Solving an equation is evaluating its solution set.**  `main in Cls(\RR) := {x in \RR | x^2 == 6}` prints `{-sqrt(6), sqrt(6)}`.  There is no other operator for it.
* **The one rule** is extensionality: `member(a, {x in D | φ})` is φ with a in the place of x.  Union, intersection, difference and complement are `or`, `and`,
  `and not` and `not` of the memberships; membership in `{a, b, …}` is `== a or == b or …`.  So `member(x, S)` for a free x is the statement
  `x == -sqrt(6) or x == sqrt(6)`, and `member(3, T)` is `true`.
* **`{x in D | φ}` declares and binds its x.**  It is declared as in an embedded declaration (§2): over an occupied name D must be contained in the class of the name,
  and a different set may use the same name with another domain.  It is bound as the parameter of a function is: x stands for the elements in φ, and nowhere else, so it never
  meets another x.  With `x in \RR := sym "x"` and `Above(m) in \RR -> Cls(\RR) := {x in \RR | x gt m}`, the set `Above(x)` holds the numbers above the parameter x.  It is
  printed with another bound name, `{x_2 in \RR | x_2 - x gt 0}`, because its statement mentions both.  In the same way `{x in \RR | q}` with `q in Prop := x gt 1` speaks
  about the parameter in q, not about the elements.  In the spec notation the bound name is a symbol of its own, `x‹∈ℝ›`, declared like any other
  (`x‹∈ℝ› ∶ ℝ`, `x‹∈ℝ› ≔ (sym "x")`): `(setb x‹∈ℝ› φ)`.  An embedded declaration may stand in front of a set as well as in front of a statement:
  `[{(sym "y") in \RR}] {x in \RR | x + y == 3}` has a parameter y.
* **Simplest forms.**  The statement of a set is simplified as in §4.  When the result is a finite list of elements, the value is `{a, b, …}` without repetitions
  (`{}` for a contradiction); otherwise it is `{x in D | φ'}` with the simplest φ' (`{x in \RR | true}` is all of ℝ).  A set whose membership cannot be written as a
  statement about a symbol stays as it is: `compl({1, 2})`.
* **One class of elements.**  The elements of `{a, b, …}`, and the sets of one operation or of one list, are read in the least class that contains them all:
  `union(S, {1})` is a set of reals, `{1, sqrt(2)}` too.  A written-out set is widened when a function wants a larger class; a set-builder keeps its D, because
  another D is another set: `{x in \QQ | x^2 == 6}` is `{}`.
* **Errors**: *the condition of a set is a statement, not a term of class …*; *a set has its elements in a number class …, not over …* (no sets of strings, or of sets);
  *the elements of a set have one class, not …*; and those of §2.
* `[{` opens an embedded declaration only when `sym "…"` or `(sym "…"` follows it; otherwise it is a list whose first element is a set.
* Not there yet: equality and inclusion of sets (`S == T`), quantifiers over a set, set-builders with several names.

## 8. Where it is implemented

| part | file | what it does |
|:--|:--|:--|
| declarations | `lib/param.imo`, `pymo/hum.py`, `pymo/imo.py`, `pymo/imotypes.py` | §2: `sym`, `unknown`, `Param`, `Code`; the embedded declaration; the static errors; the symbols x‹D›; `DemandError`, `PlaceholderError` |
| statements | `pymo/imotypes.py` | the table of §3; statements are marked `('quote', φ, …)`; `prop`/`decide` coercions with costs 1/2; list/pair literals fitted element by element |
| codes | `pymo/quote.py`, `haskimo/src/I1/Quote.hs` | φ ↦ `(simplify′ ε⌜⌝ ⌜φ⌝)`; free parameters as symbol codes (declaration order) with `⌜𝔲 k⌝` entries |
| Prop | `lib/prove.imo` | `Ω`, `prop`, `decide`, `∧Ω ∨Ω ¬Ω ⇒Ω ⇔Ω` (true/false absorbed when used as values), the prover of `docs/prove.md` |
| engine | `lib/solve.imo` | `simplify′` (§4, §5) |
| sets | `lib/sets.imo`, `pymo/hum.py`, `pymo/imotypes.py`, `pymo/quote.py` | §7: `Cls`, `setb`, `enum`, the operations; `set′ ε⌜⌝ ⌜S⌝`, the value of a set term; membership (`el_st`) is unfolded by `lib/prove.imo` |
| printing | `pymo/output.py` | §6: `Speller` (hum), `Printer.reread` (spec, bin) |

`examples/predicates.hum.imo` is the program of §1 with the further cases of §4; `tests/test_predicates.py` tests the compiler side
with any engine and the simplest forms end to end once the engine is merged.

## 9. Why this is the right place for the line between evaluation and logic

On ℚ[i] every closed relation is decided by evaluation, in time polynomial in the number of digits.  On ℝ[i] equality is undecidable
in general and with free parameters a statement denotes a *set*; the most that can be returned is an equivalent statement in a form from
which the answer can be read off — exactly true or false when it is a tautology or a contradiction.  The engine is a growing
collection of decision procedures (each sound); what it cannot decide it returns simplified, never guessed.
