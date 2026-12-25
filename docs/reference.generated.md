### Classes

| spec | bin | human | class | meaning |
|:--:|:--|:--|:--|:--|
| `𝔹` | `.1.` | `Bool` | class | Booleans ⊤ ⊥ (also the digits 1 and 0) |
| `𝔇` | `.11.` | `Digits` | class | digit strings = Gaussian integers in base i−1 (representation of ℤ[i]); ≣ 𝔏 𝔹 |
| `ℕ` | `.1010.` | `\NN` | class | natural numbers |
| `ℤ` | `.1011.` | `\ZZ` | class | integers |
| `ℚ` | `.1100.` | `\QQ` | class | real rationals |
| `ℝ` | `.1101.` | `\RR` | class | real numbers (lazy streams of ℚ[i] with imaginary part 0) |
| `ℤ[i]` | `.1110.` | `\Z` | class | **the foundation**: Gaussian integers, binary strings in base i − 1 |
| `ℚ[i]` | `.1111.` | `\Q` | class | Gaussian rationals: pairs (numerator, denominator) of Gaussian integers |
| `ℝ[i]` | `.10000.` | `\R`, `\CC` | class | lazy complex numbers = streams over ℚ[i]  (= ℂ, \R, \CC);  ≣ 𝔖 ℚ[i] |
| `𝔻` | `.10001.` | `\D` | class | Cayley–Dickson tower over ℚ[i]  (complex numbers → quaternions → octonions → sedenions → …, depth unbounded);  ≣ 𝔗 ℚ[i] |
| `𝕮` | `.10010.` | `Char` | class | characters (a code point, as a natural numeral) |
| `𝕊` | `.10011.` | `String` | class | strings;  ≣ 𝔏 𝕮 |
| `→` | `.101.` | `->` | class | function class  A → B |
| `𝔏` | `.110.` | `List` | class | lazy lists |
| `𝔖` | `.111.` | `Stream` | class | infinite streams |
| `𝔗` | `.1000.` | `CD` | class | Cayley–Dickson trees over a class |
| `𝔄` | `.1001.` | `Alg` | class | algebra records over a class (+ × neg conj 0 1) |
| `𝔓` | `.100.` | `Pair` | class | pairs |

### Logic, pairs, lists, text

| spec | bin | human | class | meaning |
|:--:|:--|:--|:--|:--|
| `⊤` | `.11001.` | `true` | `𝔹` | true |
| `⊥` | `.11010.` | `false` | `𝔹` | false |
| `¬` | `.11101.` | `not (prefix)` | `𝔹 → 𝔹` | not |
| `∧` | `.11110.` | `*`, `and`, `min` | `𝔹 → 𝔹 → 𝔹` | and |
| `∨` | `.11111.` | `+`, `or`, `max` | `𝔹 → 𝔹 → 𝔹` | or |
| `⊻` | `.100000.` | `xor` | `𝔹 → 𝔹 → 𝔹` | xor |
| `⋔` | `.100011.` | `if` | `𝔹 → α → α → α` | if b then x else y |
| `⊗` | `.100100.` | `maplet`, `pair` | `α → β → (𝔓 α β)` | pair |
| `◀` | `.100110.` | `fst` | `(𝔓 α β) → α` | first component |
| `▶` | `.100111.` | `snd` | `(𝔓 α β) → β` | second component |
| `∷` | `.101000.` | `cons` | `α → (𝔏 α) → (𝔏 α)` | cons |
| `⊘` | `.101010.` | `nil` | `(𝔏 α)` | empty list |
| `⌃` | `.101011.` |  | `(𝔏 𝔹) → 𝔹` | head digit |
| `⌄` | `.101100.` | `tail` | `(𝔏 α) → (𝔏 α)` | tail |
| `∅` | `.101101.` | `isnil` | `(𝔏 α) → 𝔹` | is the list empty? |
| `≡` | `.101110.` |  | `𝔇 → 𝔇 → 𝔹` | digit strings equal (trailing zeros ignored) |
| `𝕓` | `.101111.` |  | `𝔇 → 𝔇` | multiply by (i−1): prepend the digit 0 |
| `⧺` | `.110000.` | `++` | `(𝔏 α) → (𝔏 α) → (𝔏 α)` | append |
| `⫶` | `.110001.` | `map` | `(α → β) → (𝔏 α) → (𝔏 β)`<br>`(α → β) → (𝔖 α) → (𝔖 β)` | map |
| `ℓ` | `.1000101.` | `length` | `(𝔏 α) → ℕ` | length |
| `ord` | `.1000100.` | `ord` | `𝕮 → ℕ` | code point of a Char |

### Numbers: ℤ[i] digit arithmetic and the field ℚ[i]

| spec | bin | human | class | meaning |
|:--:|:--|:--|:--|:--|
| `⊞ᶻ` | `.110111.` |  | `𝔇 → 𝔇 → 𝔇` | ℤ[i] addition on digit strings |
| `⊠ᶻ` | `.111000.` |  | `𝔇 → 𝔇 → 𝔇` | ℤ[i] multiplication (shift-and-add) |
| `∗ᶻ` | `.111001.` |  | `𝔇 → 𝔇` | ℤ[i] conjugation  z̄ = d₀ + 110·conj(z′) |
| `⊞` | `.111010.` | `+` | `ℕ → ℕ → ℕ`<br>`ℤ → ℤ → ℤ`<br>`ℚ → ℚ → ℚ`<br>`ℤ[i] → ℤ[i] → ℤ[i]`<br>`ℚ[i] → ℚ[i] → ℚ[i]` | addition |
| `⊟` | `.1001001.` | `-` | `ℤ → ℤ → ℤ`<br>`ℚ → ℚ → ℚ`<br>`ℤ[i] → ℤ[i] → ℤ[i]`<br>`ℚ[i] → ℚ[i] → ℚ[i]` | subtraction |
| `⊠` | `.111011.` | `*` | `ℕ → ℕ → ℕ`<br>`ℤ → ℤ → ℤ`<br>`ℚ → ℚ → ℚ`<br>`ℤ[i] → ℤ[i] → ℤ[i]`<br>`ℚ[i] → ℚ[i] → ℚ[i]` | multiplication |
| `⊖` | `.111100.` | `- (prefix)` | `ℤ → ℤ`<br>`ℚ → ℚ`<br>`ℤ[i] → ℤ[i]`<br>`ℚ[i] → ℚ[i]` | negation |
| `∗` | `.111101.` | `conj` | `ℕ → ℕ`<br>`ℤ → ℤ`<br>`ℚ → ℚ`<br>`ℤ[i] → ℤ[i]`<br>`ℚ[i] → ℚ[i]` | complex conjugation |
| `÷` | `.111110.` | `/` | `ℚ → ℚ → ℚ`<br>`ℚ[i] → ℚ[i] → ℚ[i]` | division (denominator must be non-zero) |
| `≐` | `.111111.` | `==` | `ℚ[i] → ℚ[i] → 𝔹` | equality of ℚ[i] elements (cross-multiplied) |
| `⩾` | `.1000010.` | `>=`, `geq` | `ℚ → ℚ → 𝔹` | x ≥ y on ℚ |
| `⩽` | `.1000110.` | `<=`, `leq` | `ℚ → ℚ → 𝔹` | x ≤ y |
| `≻` | `.1000111.` | `>`, `gt` | `ℚ → ℚ → 𝔹` | x > y |
| `≺` | `.1001000.` | `<`, `lt` | `ℚ → ℚ → 𝔹` | x < y |

### Algebras, lazy ℝ[i], series

| spec | bin | human | class | meaning |
|:--:|:--|:--|:--|:--|
| `⌘` | `.1001010.` |  | `(α → α → α) → (α → α → α) → (α → α) → (α → α) → α → α → (𝔄 α)` | build an algebra record |
| `Ⓐ` | `.1001100.` |  | `(𝔄 α) → α → α → α` | record: add |
| `Ⓜ` | `.1001101.` |  | `(𝔄 α) → α → α → α` | record: multiply |
| `Ⓝ` | `.1001110.` |  | `(𝔄 α) → α → α` | record: negate |
| `Ⓒ` | `.1001111.` |  | `(𝔄 α) → α → α` | record: conjugate |
| `Ⓩ` | `.1010000.` |  | `(𝔄 α) → α` | record: zero |
| `Ⓞ` | `.1010001.` |  | `(𝔄 α) → α` | record: one |
| `𝔸ℚ[i]` | `.1010010.` | `algQ` | `(𝔄 ℚ[i])` | the algebra ℚ[i] |
| `𝕃` | `.1011000.` |  | `(𝔄 α) → (𝔄 (𝔖 α))` | algebra of lazy streams over an algebra (pointwise) |
| `𝔸ℝ[i]` | `.1011001.` | `algR` | `(𝔄 ℝ[i])` | the algebra ℝ[i] = 𝕃 𝔸ℚ[i] |
| `⇡` | `.1011010.` | `embed` | `ℚ → ℝ`<br>`ℚ[i] → ℝ[i]` | embed a constant into streams (ℚ[i] → ℝ[i]) |
| `⊕` | `.1011011.` | `+` | `ℝ → ℝ → ℝ`<br>`ℝ[i] → ℝ[i] → ℝ[i]` | ℝ[i] addition |
| `⊟ᴿ` | `.1111000.` | `-` | `ℝ → ℝ → ℝ`<br>`ℝ[i] → ℝ[i] → ℝ[i]` | ℝ[i] subtraction |
| `⊛` | `.1011100.` | `*` | `ℝ → ℝ → ℝ`<br>`ℝ[i] → ℝ[i] → ℝ[i]` | ℝ[i] multiplication |
| `⊖ᴿ` | `.1011101.` | `- (prefix)` | `ℝ → ℝ`<br>`ℝ[i] → ℝ[i]` | ℝ[i] negation |
| `∗ᴿ` | `.1011110.` | `conj` | `ℝ → ℝ`<br>`ℝ[i] → ℝ[i]` | ℝ[i] conjugation |
| `Σ` | `.1100010.` | `sum` | `ℚ → (ℚ → ℚ) → ℝ`<br>`ℚ[i] → (ℚ[i] → ℚ[i]) → ℝ[i]` | exact series: Σ first-term ratio  gives the stream of partial sums t₀, t₀(1+ρ₁), … |

### Cayley–Dickson tower

| spec | bin | human | class | meaning |
|:--:|:--|:--|:--|:--|
| `❀` | `.1100011.` | `leaf` | `α → (𝔗 α)` | Cayley–Dickson leaf |
| `❁` | `.1100100.` | `node` | `(𝔗 α) → (𝔗 α) → (𝔗 α)` | Cayley–Dickson node (a, b) |
| `↑` | `.1101101.` | `embed` | `ℚ[i] → 𝔻` | ℚ[i] → 𝔻  (a ↦ leaf a) |
| `∔` | `.1100110.` |  | `(𝔄 α) → (𝔗 α) → (𝔗 α) → (𝔗 α)` | tower addition |
| `⊠ᵀ` | `.1101001.` |  | `(𝔄 α) → (𝔗 α) → (𝔗 α) → (𝔗 α)` | tower product (a,b)(c,d) = (ac − d*b, da + bc*) |
| `⊖ᵀ` | `.1100111.` |  | `(𝔄 α) → (𝔗 α) → (𝔗 α)` | tower negation |
| `∗ᵀ` | `.1101000.` |  | `(𝔄 α) → (𝔗 α) → (𝔗 α)` | tower conjugation (a,b)* = (a*, −b) |
| `≐ᵀ` | `.1101011.` |  | `(𝔄 α) → (α → α → 𝔹) → (𝔗 α) → (𝔗 α) → 𝔹` | tower equality (up to lifting) given an equality on the base |
| `𝕋` | `.1101010.` |  | `(𝔄 α) → (𝔄 (𝔗 α))` | algebra of Cayley–Dickson trees over an algebra |
| `⊞𝔻` | `.1101110.` | `+` | `𝔻 → 𝔻 → 𝔻` | 𝔻 addition |
| `⊟𝔻` | `.1111001.` | `-` | `𝔻 → 𝔻 → 𝔻` | 𝔻 subtraction |
| `⊠𝔻` | `.1101111.` | `*` | `𝔻 → 𝔻 → 𝔻` | 𝔻 multiplication |
| `⊖𝔻` | `.1110000.` | `- (prefix)` | `𝔻 → 𝔻` | 𝔻 negation |
| `∗𝔻` | `.1110001.` | `conj` | `𝔻 → 𝔻` | 𝔻 conjugation |
| `𝕛` | `.1110010.` | `j` | `𝔻` | the generator (0, 1):  j² = −1 |
| `𝕜` | `.1110011.` | `k` | `𝔻` | i·j |

### Function spaces

| spec | bin | human | class | meaning |
|:--:|:--|:--|:--|:--|
| `𝔉` | `.1110100.` |  | `(𝔄 α) → (𝔄 (ℚ[i] → α))` | function-space algebra  ℚ[i] → A  (pointwise, infinite-dimensional) |
| `⟨⟩` | `.1110110.` | `inner` | `(𝔄 α) → (ℚ[i] → α) → (ℚ[i] → α) → (𝔖 α)` | inner product ⟨f,g⟩ = Σ conj(f n)·g n  as a stream of partial sums |
| `δ` | `.1110111.` | `delta` | `(𝔄 α) → ℚ[i] → ℚ[i] → α` | standard basis vector δₘ(n) = 1 if n = m else 0 |

### Bounded quantifiers and ranges

| spec | bin | human | class | meaning |
|:--:|:--|:--|:--|:--|
| `∀ₗ` | `.1111010.` | `forall` | `(α → 𝔹) → (𝔏 α) → 𝔹` |  |
| `∃ₗ` | `.1111011.` | `exists` | `(α → 𝔹) → (𝔏 α) → 𝔹` |  |
| `⍳` | `.1111101.` | `range` | `ℕ → (𝔏 ℕ)` |  |

### Analysis (power series)

| spec | bin | human | class | meaning |
|:--:|:--|:--|:--|:--|
| `exp` | `.1111110.` | `exp` | `ℚ → ℝ`<br>`ℚ[i] → ℝ[i]` |  |
| `sin` | `.10000000.` | `sin` | `ℚ → ℝ`<br>`ℚ[i] → ℝ[i]` |  |
| `cos` | `.10000001.` | `cos` | `ℚ → ℝ`<br>`ℚ[i] → ℝ[i]` |  |

### Comparisons and exact arithmetic on ℚ[i]

| spec | bin | human | class | meaning |
|:--:|:--|:--|:--|:--|
| `𝔒` | `.10010100.` | `Ordering` | class | comparisons: ⋖ less, ≖ same, ⋗ greater (also the three values of a predicate: false, undetermined, true) |
| `⋖` | `.10010101.` | `less` | `𝔒` | less |
| `≖` | `.10010110.` | `same` | `𝔒` | same |
| `⋗` | `.10010111.` | `greater` | `𝔒` | greater |
| `⋚` | `.10011110.` | `compare` | `ℚ → ℚ → 𝔒` | three-way comparison on ℚ (one pass over the digits) |
| `⊜` | `.10101111.` | `canon` | `ℕ → ℕ`<br>`ℤ → ℤ`<br>`ℚ → ℚ`<br>`ℤ[i] → ℤ[i]`<br>`ℚ[i] → ℚ[i]` | canonical form z/m: m the least natural with m·x ∈ ℤ[i]; equal values have identical forms |
| `numer` | `.10110001.` | `numer` | `ℚ → ℤ`<br>`ℚ[i] → ℤ[i]` | z of the canonical form |
| `denom` | `.10110010.` | `denom` | `ℚ[i] → ℕ` | m of the canonical form |
| `ℜ` | `.10110011.` | `re` | `ℚ[i] → ℚ` | real part |
| `ℑ` | `.10110100.` | `im` | `ℚ[i] → ℚ` | imaginary part |
| `𝒩` | `.10110101.` | `norm` | `ℚ[i] → ℚ` | norm x·x̄ = |x|² |
| `⌊` | `.10110110.` | `floor` | `ℚ → ℤ` | floor |
| `⌈` | `.10110111.` | `ceil` | `ℚ → ℤ` | ceiling |
| `round` | `.10111000.` | `round` | `ℚ → ℤ` | nearest integer (halves up) |
| `div` | `.10111001.` | `div` | `ℕ → ℕ → ℕ`<br>`ℤ → ℤ → ℤ` | integer division (floor; x div 0 = 0) |
| `mod` | `.10111010.` | `mod` | `ℕ → ℕ → ℕ`<br>`ℤ → ℤ → ℤ` | remainder (floor; x mod 0 = x) |
| `abs` | `.10111011.` | `abs` | `ℕ → ℕ`<br>`ℤ → ℕ`<br>`ℚ → ℚ` | absolute value |
| `sgn` | `.10111100.` | `sgn` | `ℚ → ℤ` | sign −1, 0, 1 |
| `max` | `.10111101.` | `max` | `ℕ → ℕ → ℕ`<br>`ℤ → ℤ → ℤ`<br>`ℚ → ℚ → ℚ` | maximum |
| `min` | `.10111110.` | `min` | `ℕ → ℕ → ℕ`<br>`ℤ → ℤ → ℤ`<br>`ℚ → ℚ → ℚ` | minimum |
| `gcd` | `.11000100.` | `gcd` | `ℕ → ℕ → ℕ`<br>`ℤ → ℤ → ℕ`<br>`ℤ[i] → ℤ[i] → ℤ[i]` | gcd (binary gcd on ℤ; Gaussian Euclid on ℤ[i], normalised Re > 0, Im ≥ 0) |
| `lcm` | `.11000101.` | `lcm` | `ℕ → ℕ → ℕ`<br>`ℤ → ℤ → ℕ` | lcm |
| `quo` | `.11000110.` | `quo` | `ℤ[i] → ℤ[i] → ℤ[i]` | Gaussian quotient (nearest) |
| `rem` | `.11000111.` | `rem` | `ℤ[i] → ℤ[i] → ℤ[i]` | Gaussian remainder, N(r) ≤ N(b)/2 |
| `^` | `.11001001.` | `^` | `ℕ → ℕ → ℕ`<br>`ℤ → ℕ → ℤ`<br>`ℚ → ℕ → ℚ`<br>`ℤ[i] → ℕ → ℤ[i]`<br>`ℚ[i] → ℕ → ℚ[i]`<br>`ℚ → ℤ → ℚ`<br>`ℚ[i] → ℤ → ℚ[i]` | power (square-and-multiply on the exponent digits; negative exponents on ℚ, ℚ[i]) |
| `fact` | `.11001011.` | `factorial` | `ℕ → ℕ` | factorial |
| `choose` | `.11001101.` | `choose` | `ℕ → ℕ → ℕ` | binomial coefficient |
| `isqrt` | `.11010010.` | `isqrt` | `ℕ → ℕ` | ⌊√n⌋ (Newton) |

### Lists, streams, Booleans, digits, characters

| spec | bin | human | class | meaning |
|:--:|:--|:--|:--|:--|
| `⇒` | `.11010011.` | `implies` | `𝔹 → 𝔹 → 𝔹` | implies |
| `⇔` | `.11010100.` | `iff` | `𝔹 → 𝔹 → 𝔹` | iff |
| `hd` | `.11010101.` | `head` | `(𝔏 α) → α` | the first element of a list that is not empty |
| `foldr` | `.11010110.` | `foldr` | `(α → β → β) → β → (𝔏 α) → β` | right fold |
| `foldl` | `.11010111.` | `foldl` | `(β → α → β) → β → (𝔏 α) → β` | left fold |
| `filter` | `.11011000.` | `filter` | `(α → 𝔹) → (𝔏 α) → (𝔏 α)` | filter |
| `take` | `.11011010.` | `take` | `ℕ → (𝔏 α) → (𝔏 α)`<br>`ℕ → (𝔖 α) → (𝔏 α)` | first n elements |
| `drop` | `.11011100.` | `drop` | `ℕ → (𝔏 α) → (𝔏 α)`<br>`ℕ → (𝔖 α) → (𝔖 α)` | all but the first n |
| `nth` | `.11011101.` | `nth` | `(𝔏 α) → ℕ → α`<br>`(𝔖 α) → ℕ → α` | element n (from 0) of a list that has one |
| `last` | `.11011110.` | `last` | `(𝔏 α) → α` | the last element of a list that is not empty |
| `reverse` | `.11011111.` | `reverse` | `(𝔏 α) → (𝔏 α)` | reverse |
| `concat` | `.11100000.` | `concat` | `(𝔏 (𝔏 α)) → (𝔏 α)` | concatenation of a list of lists |
| `zip` | `.11100001.` | `zip` | `(𝔏 α) → (𝔏 β) → (𝔏 (𝔓 α β))` | pairs |
| `zipwith` | `.11100010.` | `zipwith` | `(α → β → γ) → (𝔏 α) → (𝔏 β) → (𝔏 γ)`<br>`(α → β → γ) → (𝔖 α) → (𝔖 β) → (𝔖 γ)` | zip with a function |
| `replicate` | `.11100011.` | `replicate` | `ℕ → α → (𝔏 α)` | n copies |
| `iterate` | `.11100100.` | `iterate` | `(α → α) → α → (𝔖 α)` | x, f x, f (f x), … |
| `tabulate` | `.11100101.` | `seq` | `(ℕ → α) → (𝔖 α)` | the stream f(0), f(1), … |
| `sumof` | `.11100110.` | `sumof` | `(𝔏 ℕ) → ℕ`<br>`(𝔏 ℤ) → ℤ`<br>`(𝔏 ℚ) → ℚ`<br>`(𝔏 ℚ[i]) → ℚ[i]` | sum of a list |
| `prodof` | `.11100111.` | `prodof` | `(𝔏 ℕ) → ℕ`<br>`(𝔏 ℤ) → ℤ`<br>`(𝔏 ℚ) → ℚ`<br>`(𝔏 ℚ[i]) → ℚ[i]` | product of a list |
| `elem` | `.11101000.` | `elem` | `ℚ[i] → (𝔏 ℚ[i]) → 𝔹` | membership in a list (≐) |
| `upto` | `.11101001.` | `upto` | `ℕ → ℕ → (𝔏 ℕ)`<br>`ℤ → ℤ → (𝔏 ℤ)` | a, a+1, …, b |
| `sort` | `.11101011.` | `sort` | `(𝔏 ℕ) → (𝔏 ℕ)`<br>`(𝔏 ℤ) → (𝔏 ℤ)`<br>`(𝔏 ℚ) → (𝔏 ℚ)` | insertion sort on ℚ |
| `eqlist` | `.11101100.` | `eqlist` | `(α → α → 𝔹) → (𝔏 α) → (𝔏 α) → 𝔹` | equality of lists given an equality of elements |
| `≐ˢ` | `.11101101.` | `==` | `𝕊 → 𝕊 → 𝔹` | equality of strings |
| `band` | `.11110001.` | `band` | `ℤ[i] → ℤ[i] → ℤ[i]` | digit-wise and of base-(i−1) expansions |
| `bor` | `.11110010.` | `bor` | `ℤ[i] → ℤ[i] → ℤ[i]` | digit-wise or |
| `bxor` | `.11110011.` | `bxor` | `ℤ[i] → ℤ[i] → ℤ[i]` | digit-wise xor |
| `shl` | `.11110100.` | `shl` | `ℤ[i] → ℕ → ℤ[i]` | z·bⁿ (prepend n zero digits) |
| `shr` | `.11110101.` | `shr` | `ℤ[i] → ℕ → ℤ[i]` | drop the n lowest digits |
| `ndigits` | `.11110110.` | `ndigits` | `ℤ[i] → ℕ` | number of digits of the expansion |
| `digit` | `.11110111.` | `digit` | `ℤ[i] → ℕ → 𝔹` | digit n of the expansion |
| `𝕔` | `.11111000.` |  | `ℕ → 𝕮` | the Char with a code point (unchecked; how bin writes a Char literal) |
| `chr` | `.11111001.` | `chr` | `ℕ → 𝕮` | the Char with a code point (U+FFFD outside Unicode) |

### Analysis on the lazy ℝ[i]

| spec | bin | human | class | meaning |
|:--:|:--|:--|:--|:--|
| `÷ᴿ` | `.11111010.` | `/` | `ℝ → ℝ → ℝ`<br>`ℝ[i] → ℝ[i] → ℝ[i]` | pointwise division of streams |
| `ℜᴿ` | `.11111011.` | `re` | `ℝ[i] → ℝ` | real part of a lazy complex number |
| `ℑᴿ` | `.11111100.` | `im` | `ℝ[i] → ℝ` | imaginary part |
| `⟐` | `.11111110.` | `diag` | `(α → (𝔖 β)) → (𝔖 α) → (𝔖 β)` | diagonal: element n of f(xₙ) — extends a function to lazy arguments |
| `√` | `.100000100.` | `sqrt` | `ℚ → ℝ`<br>`ℚ[i] → ℝ[i]` | square root: element n is ⌊√(x·4ⁿ)⌋/2ⁿ (within 2⁻ⁿ); principal root on ℚ[i] |
| `log` | `.100000101.` | `log` | `ℚ → ℝ`<br>`ℚ[i] → ℝ[i]` | logarithm (artanh series), x > 0 / Re z > 0 |
| `atan` | `.100000110.` | `atan` | `ℚ → ℝ` | arctangent (Euler's series, every real x) |
| `sinh` | `.100000111.` | `sinh` | `ℚ → ℝ`<br>`ℚ[i] → ℝ[i]` | hyperbolic sine |
| `cosh` | `.100001000.` | `cosh` | `ℚ → ℝ`<br>`ℚ[i] → ℝ[i]` | hyperbolic cosine |
| `tan` | `.100001001.` | `tan` | `ℚ → ℝ`<br>`ℚ[i] → ℝ[i]` | tangent (pointwise sin/cos) |
| `tanh` | `.100001010.` | `tanh` | `ℚ → ℝ`<br>`ℚ[i] → ℝ[i]` | hyperbolic tangent |
| `expᴿ` | `.100001011.` | `exp` | `ℝ → ℝ`<br>`ℝ[i] → ℝ[i]` | exp of a lazy argument |
| `sinᴿ` | `.100001100.` | `sin` | `ℝ → ℝ`<br>`ℝ[i] → ℝ[i]` | sin of a lazy argument |
| `cosᴿ` | `.100001101.` | `cos` | `ℝ → ℝ`<br>`ℝ[i] → ℝ[i]` | cos of a lazy argument |
| `√ᴿ` | `.100001110.` | `sqrt` | `ℝ → ℝ`<br>`ℝ[i] → ℝ[i]` | √ of a lazy argument |
| `logᴿ` | `.100001111.` | `log` | `ℝ → ℝ` | log of a lazy argument |
| `atanᴿ` | `.100010000.` | `atan` | `ℝ → ℝ` | atan of a lazy argument |
| `absᴿ` | `.100010001.` | `abs` | `ℝ[i] → ℝ` | |z| of a lazy complex number |
| `∂` | `.100010100.` | `deriv` | `(ℚ → ℚ) → ℚ → ℝ`<br>`(ℚ[i] → ℚ[i]) → ℚ[i] → ℝ[i]` | derivative: central differences with h = 2⁻ⁿ |
| `∫` | `.100010110.` | `integral` | `(ℚ → ℚ) → ℚ → ℚ → ℝ` | integral: midpoint rule with n + 1 parts |

### Linear algebra (exact)

| spec | bin | human | class | meaning |
|:--:|:--|:--|:--|:--|
| `vadd` | `.100010111.` | `vadd` | `(𝔏 ℚ[i]) → (𝔏 ℚ[i]) → (𝔏 ℚ[i])` | vector sum |
| `vscale` | `.100011000.` | `vscale` | `ℚ[i] → (𝔏 ℚ[i]) → (𝔏 ℚ[i])` | scalar times vector |
| `dot` | `.100011001.` | `dot` | `(𝔏 ℚ[i]) → (𝔏 ℚ[i]) → ℚ[i]` | dot product |
| `madd` | `.100011010.` | `+`, `madd` | `(𝔏 (𝔏 ℚ[i])) → (𝔏 (𝔏 ℚ[i])) → (𝔏 (𝔏 ℚ[i]))` | matrix sum |
| `transpose` | `.100011011.` | `transpose` | `(𝔏 (𝔏 α)) → (𝔏 (𝔏 α))` | transpose |
| `mmul` | `.100011100.` | `*`, `mmul` | `(𝔏 (𝔏 ℚ[i])) → (𝔏 (𝔏 ℚ[i])) → (𝔏 (𝔏 ℚ[i]))` | matrix product |
| `mvec` | `.100011101.` | `*`, `mvec` | `(𝔏 (𝔏 ℚ[i])) → (𝔏 ℚ[i]) → (𝔏 ℚ[i])` | matrix times vector |
| `unitv` | `.100011110.` | `unitv` | `ℕ → ℕ → (𝔏 ℚ[i])` | unit vector |
| `idm` | `.100011111.` | `identity` | `ℕ → (𝔏 (𝔏 ℚ[i]))` | identity matrix |
| `det` | `.100100010.` | `det` | `(𝔏 (𝔏 ℚ[i])) → ℚ[i]` | determinant (exact elimination) |
| `solve` | `.100100101.` | `solve` | `(𝔏 (𝔏 ℚ[i])) → (𝔏 ℚ[i]) → (𝔏 ℚ[i])` | solution of A x = b (A invertible) |
| `inverse` | `.100100111.` | `inverse` | `(𝔏 (𝔏 ℚ[i])) → (𝔏 (𝔏 ℚ[i]))` | inverse matrix |

### Sets as characteristic functions

| spec | bin | human | class | meaning |
|:--:|:--|:--|:--|:--|
| `∈` | `.100101000.` | `member` | `α → (α → 𝔹) → 𝔹` | membership (a set is its test) |
| `∅ˢ` | `.100101001.` | `emptyset` | `α → 𝔹` | the empty set |
| `𝕌` | `.100101010.` | `univ` | `α → 𝔹` | the universal set |
| `∪` | `.100101011.` | `+`, `or`, `max`, `union` | `(α → 𝔹) → (α → 𝔹) → α → 𝔹` | union |
| `∩` | `.100101100.` | `*`, `and`, `min`, `inter` | `(α → 𝔹) → (α → 𝔹) → α → 𝔹` | intersection |
| `∖` | `.100101101.` | `setminus` | `(α → 𝔹) → (α → 𝔹) → α → 𝔹` | difference |
| `∁` | `.100101110.` | `compl` | `(α → 𝔹) → α → 𝔹` | complement |
| `setof` | `.100101111.` | `setof` | `(𝔏 ℚ[i]) → ℚ[i] → 𝔹` | the set of the elements of a list |
| `members` | `.100110000.` | `members` | `(α → 𝔹) → (𝔏 α) → (𝔏 α)` | the members of a set among a list |

### Text

| spec | bin | human | class | meaning |
|:--:|:--|:--|:--|:--|
| `dec` | `.101001111.` | `str` | `ℤ → 𝕊` | an integer in decimal (Horner on decimal digits, no division) |
| `bits` | `.101010000.` | `bits` | `ℤ[i] → 𝕊` | a Gaussian integer in base i − 1 |
| `showq` | `.101010001.` | `str` | `ℚ → 𝕊` | a real rational as text |
| `showc` | `.101010011.` | `str`, `decode` | `ℚ[i] → 𝕊` | a Gaussian rational as human-notation text |
| `showb` | `.101010100.` | `str` | `𝔹 → 𝕊` | true / false |
| `decimals` | `.101010101.` | `decimals` | `ℚ → ℕ → 𝕊` | x rounded to k decimal places |
| `unlines` | `.101010110.` | `unlines` | `(𝔏 𝕊) → 𝕊` | join lines |
| `join` | `.101010111.` | `join` | `𝕊 → (𝔏 𝕊) → 𝕊` | join with a separator |

### Predicates on ℝ[i]: relations decided by logic (lib/prove.imo)

| spec | bin | human | class | meaning |
|:--:|:--|:--|:--|:--|
| `≐ᴿ` | `.101110100.` | `==` | `ℝ[i] → ℝ[i] → Ω` | equality of elements of ℝ[i]: a predicate (true, false or undetermined) |
| `≠ᴿ` | `.101110101.` | `/=` | `ℝ[i] → ℝ[i] → Ω` | ≠ on ℝ[i]: a predicate |
| `≺ᴿ` | `.101110110.` | `<`, `lt` | `ℝ → ℝ → Ω` | < on ℝ: a predicate |
| `⩽ᴿ` | `.101110111.` | `<=`, `leq` | `ℝ → ℝ → Ω` | ≤ on ℝ |
| `≻ᴿ` | `.101111000.` | `>`, `gt` | `ℝ → ℝ → Ω` | > on ℝ |
| `⩾ᴿ` | `.101111001.` | `>=`, `geq` | `ℝ → ℝ → Ω` | ≥ on ℝ |
| `≠` | `.101111010.` | `/=` | `ℚ[i] → ℚ[i] → 𝔹` | ≠ on ℚ[i] |
| `⍰` | `.101100011.` |  | `𝔹` | undetermined: absorbs its arguments; reported by the host, never printed as true or false |
| `ι` | `.110011.` | `iverson` | `𝔹 → ℕ` | Iverson bracket ⊤ ↦ 1, ⊥ ↦ 0 (canonical coercion 𝔹 → ℕ) |
| `supp` | `.101100111.` | `supp` | `ℕ → 𝔹` | support: n ↦ (n ≠ 0) |
| `𝔔` | `.101011000.` |  | class | codes of terms (terms written with numbers) |
| `𝔮ⁿ` | `.101011001.` |  | `α → 𝔔` | code of a value |
| `𝔮ˢ` | `.101011010.` |  | `𝔇 → 𝔔` | code of a symbol (its doc 1 code) |
| `𝔮ᵃ` | `.101011011.` |  | `𝔔 → 𝔔 → 𝔔` | code of an application |
| `𝔮ˡ` | `.101011100.` |  | `𝔔 → 𝔔` | code of a λ |
| `𝔮ᵛ` | `.101011101.` |  | `𝔇 → 𝔔` | code of a bound variable (de Bruijn) |
| `unfold` | `.101110011.` |  | `(𝔏 (𝔓 𝔇 𝔔)) → 𝔔 → (𝔓 𝔹 𝔔)` | logical expansion (definitions, β-reduction) |
| `normR` | `.111010110.` |  | `(𝔏 (𝔓 𝔇 𝔔)) → 𝔇 → 𝔔 → (𝔏 α)` | ring normal form of an ℝ[i] code |
| `evQ` | `.110011010.` |  | `(𝔏 (𝔓 𝔇 𝔔)) → 𝔇 → (𝔏 ℚ[i]) → 𝔔 → (𝔓 𝔹 ℚ[i])` | evaluation of a ℚ[i] code |
| `ratQ` | `.110110001.` |  | `(𝔏 (𝔓 𝔇 𝔔)) → 𝔇 → 𝔔 → (𝔓 𝔹 (𝔓 (𝔏 ℚ[i]) (𝔓 (𝔏 ℚ[i]) (𝔏 ℚ[i]))))` | rational form of a ratio k ↦ ρ(k) |
| `recog` | `.111010011.` |  | `𝔔 → (𝔓 (𝔏 ℚ[i]) (𝔓 (𝔏 ℚ[i]) (𝔏 ℚ[i]))) → (𝔏 α)` | proof rules: exp, sinh/cosh (sine, cosine) series as exponentials |
| `≡ˢ` | `.110111001.` |  | `(𝔓 𝔔 (𝔓 (𝔏 ℚ[i]) (𝔓 (𝔏 ℚ[i]) (𝔏 ℚ[i])))) → (𝔓 𝔔 (𝔓 (𝔏 ℚ[i]) (𝔓 (𝔏 ℚ[i]) (𝔏 ℚ[i])))) → 𝔹` | isomorphism of two series |
| `certs` | `.111100001.` |  | `(𝔏 ℚ[i]) → (𝔏 ℚ[i]) → (𝔏 ℚ[i]) → (𝔏 (𝔓 𝔹 (𝔓 ℚ[i] ℚ)))` | certified discs of a series (ratio test) |
| `eqᴾ` | `.111100111.` |  | `(𝔏 α) → 𝔒` | decide x = 0 |
| `sgnᴾ` | `.111101000.` |  | `(𝔏 α) → 𝔒` | decide the sign of x |
| `fo` | `.111101001.` |  | `(𝔏 (𝔓 𝔇 𝔔)) → 𝔇 → 𝔔 → 𝔒` | three-valued logic over relations |

### Lists and streams, more Boolean connectives, digit-wise ("bitwise") (`lib/list.imo`)

| spec | bin | human | class | meaning |
|:--:|:--|:--|:--|:--|
| `nth₀` | `.1000111011010.` |  | `(𝔏 α) → ℕ → α` | … ⊥ outside of the list |
| `last₀` | `.1000111011011.` |  | `(𝔏 α) → α` | … ⊥ for the empty list |

### More of analysis on the lazy ℝ[i] (`lib/real.imo`)

| spec | bin | human | class | meaning |
|:--:|:--|:--|:--|:--|
| `^ᴿ` | `.111101111.` | `^` | `ℝ → ℤ → ℝ`<br>`ℝ[i] → ℤ → ℝ[i]` | pointwise integer power of a lazy number |

### Vectors and matrices over ℚ[i], exactly (`lib/linalg.imo`)

| spec | bin | human | class | meaning |
|:--:|:--|:--|:--|:--|
| `nu_la` | `.1000111011110.` |  | `(𝔏 α) → 𝕊 → 𝕊 → 𝕊` | "1 row", "3 rows": the length of a list with its unit |
| `vv_la` | `.1000111011101.` |  | `(𝔏 α) → (𝔏 β) → γ → γ` | two vectors of the same length |
| `mx_la` | `.1000111011111.` |  | `(𝔏 (𝔏 α)) → β → β` | a matrix: its rows have the same length |
| `sq_la` | `.1000111100001.` |  | `(𝔏 (𝔏 α)) → β → β` | a square matrix |
| `mm_la` | `.1000111100011.` |  | `(𝔏 (𝔏 α)) → (𝔏 (𝔏 β)) → γ → γ` | two matrices of the same shape |
| `ri_la` | `.1000111100100.` |  | `(𝔏 (𝔏 α)) → (𝔏 β) → γ → γ` | a system A x = b: as many components in b as rows in A |
| `vsub` | `.10111101011.` | `vsub` | `(𝔏 ℚ[i]) → (𝔏 ℚ[i]) → (𝔏 ℚ[i])` | difference of two vectors |
| `vneg` | `.10111101100.` | `vneg` | `(𝔏 ℚ[i]) → (𝔏 ℚ[i])` | negated vector |
| `outer` | `.10111101101.` | `outer` | `(𝔏 ℚ[i]) → (𝔏 ℚ[i]) → (𝔏 (𝔏 ℚ[i]))` | outer product u vᵀ (rows indexed by u) |
| `hdot` | `.10111101110.` | `hdot` | `(𝔏 ℚ[i]) → (𝔏 ℚ[i]) → ℚ[i]` | Hermitian inner product ⟨u, v⟩ = Σ conj(uₖ)·vₖ |
| `vnorm2` | `.10111101111.` | `vnorm2` | `(𝔏 ℚ[i]) → ℚ` | squared Hermitian norm Σ |vₖ|² (exact) |
| `vnorm` | `.10111110000.` | `vnorm` | `(𝔏 ℚ[i]) → ℝ` | Hermitian norm √(Σ |vₖ|²) as a lazy real |
| `proj` | `.10111110001.` | `proj` | `(𝔏 ℚ[i]) → (𝔏 ℚ[i]) → (𝔏 ℚ[i])` | proj(u, v): the orthogonal projection of u onto v (0 when v is 0) |
| `cross` | `.10111110010.` | `cross` | `(𝔏 ℚ[i]) → (𝔏 ℚ[i]) → (𝔏 ℚ[i])` | cross product of two vectors of length 3 |
| `msub` | `.10111110011.` | `-`, `msub` | `(𝔏 (𝔏 ℚ[i])) → (𝔏 (𝔏 ℚ[i])) → (𝔏 (𝔏 ℚ[i]))` | difference of two matrices |
| `mneg` | `.10111110100.` | `- (prefix)`, `mneg` | `(𝔏 (𝔏 ℚ[i])) → (𝔏 (𝔏 ℚ[i]))` | negated matrix |
| `mscale` | `.10111110101.` | `*`, `mscale` | `ℚ[i] → (𝔏 (𝔏 ℚ[i])) → (𝔏 (𝔏 ℚ[i]))` | scalar times matrix |
| `hadamard` | `.10111110110.` | `hadamard` | `(𝔏 (𝔏 ℚ[i])) → (𝔏 (𝔏 ℚ[i])) → (𝔏 (𝔏 ℚ[i]))` | entrywise (Hadamard) product |
| `htranspose` | `.10111110111.` | `htranspose` | `(𝔏 (𝔏 ℚ[i])) → (𝔏 (𝔏 ℚ[i]))` | conjugate transpose |
| `kron` | `.10111111000.` | `kron` | `(𝔏 (𝔏 ℚ[i])) → (𝔏 (𝔏 ℚ[i])) → (𝔏 (𝔏 ℚ[i]))` | Kronecker product |
| `blockdiag` | `.10111111101.` | `blockdiag` | `(𝔏 (𝔏 ℚ[i])) → (𝔏 (𝔏 ℚ[i])) → (𝔏 (𝔏 ℚ[i]))` | block diagonal matrix diag(A, B) |
| `zeros` | `.10111111110.` | `zeros` | `ℕ → ℕ → (𝔏 (𝔏 ℚ[i]))` | the m × n zero matrix |
| `trace` | `.10111111111.` | `trace` | `(𝔏 (𝔏 ℚ[i])) → ℚ[i]` | trace (sum of the diagonal) |
| `mdiag` | `.11000000000.` | `mdiag` | `(𝔏 (𝔏 ℚ[i])) → (𝔏 ℚ[i])` | the diagonal of a matrix as a vector |
| `diagm` | `.11000000001.` | `diagm` | `(𝔏 ℚ[i]) → (𝔏 (𝔏 ℚ[i]))` | the diagonal matrix with the given diagonal |
| `mpow` | `.11000000010.` | `^`, `mpow` | `(𝔏 (𝔏 ℚ[i])) → ℤ → (𝔏 (𝔏 ℚ[i]))` | A^n for a square matrix (n < 0: a power of the inverse) |
| `issymmetric` | `.11000000100.` | `issymmetric` | `(𝔏 (𝔏 ℚ[i])) → 𝔹` | A = Aᵀ |
| `ishermitian` | `.11000000110.` | `ishermitian` | `(𝔏 (𝔏 ℚ[i])) → 𝔹` | A = Aᴴ |
| `isunitary` | `.11000000111.` | `isunitary` | `(𝔏 (𝔏 ℚ[i])) → 𝔹` | Aᴴ A = I |
| `isdiagonal` | `.11000001000.` | `isdiagonal` | `(𝔏 (𝔏 ℚ[i])) → 𝔹` | every off-diagonal entry is 0 |
| `isupper` | `.11000001001.` | `isupper` | `(𝔏 (𝔏 ℚ[i])) → 𝔹` | every entry below the diagonal is 0 |
| `islower` | `.11000001010.` | `islower` | `(𝔏 (𝔏 ℚ[i])) → 𝔹` | every entry above the diagonal is 0 |
| `isinvertible` | `.11000001011.` | `isinvertible` | `(𝔏 (𝔏 ℚ[i])) → 𝔹` | A is square and det A ≠ 0 |
| `rref` | `.11000001111.` | `rref` | `(𝔏 (𝔏 ℚ[i])) → (𝔏 (𝔏 ℚ[i]))` | reduced row echelon form (pivots 1, zero rows last) |
| `rmv_la` | `.11000010010.` |  | `𝕊 → ℕ → (𝔏 α) → (𝔏 α)` | a matrix without the row ν, or a row without the element of the column ν |
| `rank` | `.11000010100.` | `rank` | `(𝔏 (𝔏 ℚ[i])) → ℕ` | rank (number of pivots) |
| `rowspace` | `.11000010101.` | `rowspace` | `(𝔏 (𝔏 ℚ[i])) → (𝔏 (𝔏 ℚ[i]))` | a basis of the row space (the non-zero rows of the reduced echelon form) |
| `colspace` | `.11000010110.` | `colspace` | `(𝔏 (𝔏 ℚ[i])) → (𝔏 (𝔏 ℚ[i]))` | a basis of the column space (the pivot columns of A, as vectors) |
| `nullspace` | `.11000011000.` | `nullspace` | `(𝔏 (𝔏 ℚ[i])) → (𝔏 (𝔏 ℚ[i]))` | a basis of the kernel {x : A x = 0} (one vector per free column) |
| `minor` | `.11000011100.` | `minor` | `(𝔏 (𝔏 ℚ[i])) → ℕ → ℕ → ℚ[i]` | minor(A, i, j): the determinant of A without row i and column j (rows and columns count from 0) |
| `cofactor` | `.11000011101.` | `cofactor` | `(𝔏 (𝔏 ℚ[i])) → ℕ → ℕ → ℚ[i]` | cofactor(A, i, j) = (−1)^(i+j)·minor(A, i, j) |
| `adjugate` | `.11000011110.` | `adjugate` | `(𝔏 (𝔏 ℚ[i])) → (𝔏 (𝔏 ℚ[i]))` | the adjugate (transpose of the cofactor matrix): A·adj(A) = det(A)·I |
| `charpoly` | `.11000100000.` | `charpoly` | `(𝔏 (𝔏 ℚ[i])) → (𝔏 ℚ[i])` | the characteristic polynomial det(xI − A) as a coefficient list, lowest degree first (monic) |
| `eigenvals` | `.11000100010.` | `eigenvals` | `(𝔏 (𝔏 ℚ[i])) → (𝔏 (𝔓 ℚ[i] ℕ))` | the eigenvalues that lie in ℚ(i), each with its algebraic multiplicity: pairs (λ, m), sorted by (Re, Im) |
| `eigvalsR` | `.11000100011.` | `eigvals` | `(𝔏 (𝔏 ℚ[i])) → (𝔏 ℝ[i])` | all eigenvalues, with multiplicity, as lazy complex numbers (element n within 2⁻ⁿ; numerical, from croots) |
| `eigvecs` | `.11000100100.` | `eigvecs` | `(𝔏 (𝔏 ℚ[i])) → ℚ[i] → (𝔏 (𝔏 ℚ[i]))` | eigvecs(A, λ): a basis of the eigenspace {x : A x = λ x} |
| `minpoly` | `.11000101001.` | `minpoly` | `(𝔏 (𝔏 ℚ[i])) → (𝔏 ℚ[i])` | the minimal polynomial (monic, lowest degree first): the least-degree monic p with p(A) = 0 (Krylov on the powers of A) |
| `linsolve` | `.11000101000.` | `linsolve` | `(𝔏 (𝔏 ℚ[i])) → (𝔏 ℚ[i]) → (𝔓 𝔹 (𝔓 (𝔏 ℚ[i]) (𝔏 (𝔏 ℚ[i]))))` | linsolve(A, b): all solutions of A x = b as (consistent?, (a particular solution, a basis of the kernel)); the solutions are x₀ + Σ cₖ nₖ |
| `lu` | `.11000101010.` | `lu` | `(𝔏 (𝔏 ℚ[i])) → (𝔓 (𝔏 (𝔏 ℚ[i])) (𝔓 (𝔏 (𝔏 ℚ[i])) (𝔏 (𝔏 ℚ[i]))))` |  |
| `gramschmidt` | `.11000110100.` | `gramschmidt` | `(𝔏 (𝔏 ℚ[i])) → (𝔏 (𝔏 ℚ[i]))` |  |
| `pinv` | `.11000110101.` | `pinv` | `(𝔏 (𝔏 ℚ[i])) → (𝔏 (𝔏 ℚ[i]))` | the Moore–Penrose pseudo-inverse of any matrix (exact) |
| `lstsq` | `.11000110111.` | `lstsq` | `(𝔏 (𝔏 ℚ[i])) → (𝔏 ℚ[i]) → (𝔏 ℚ[i])` | lstsq(A, b): the least-squares solution of minimal norm, A⁺ b |
| `smith` | `.11000111010.` | `smith` | `(𝔏 (𝔏 ℤ)) → (𝔏 ℕ)` | the invariant factors of an integer matrix (Smith normal form diagonal, without the zeros); exponential in the size: small matrices only |
| `matexp` | `.11000111110.` | `matexp` | `(𝔏 (𝔏 ℚ[i])) → (𝔖 (𝔏 (𝔏 ℚ[i])))` | the matrix exponential e^A: element n is the partial sum Σ_(j ≤ n) Aʲ/j! (entries exact) |

### Polynomials in one indeterminate over ℚ[i] (coefficient lists, lowest degree first) (`lib/poly.imo`)

| spec | bin | human | class | meaning |
|:--:|:--|:--|:--|:--|
| `poly` | `.1000001001.` | `poly` | `(𝔏 ℤ) → (𝔏 ℤ)`<br>`(𝔏 ℚ) → (𝔏 ℚ)`<br>`(𝔏 ℤ[i]) → (𝔏 ℤ[i])`<br>`ℚ[i][x] → ℚ[i][x]` | the canonical form of a polynomial: every coefficient canonical (⊜), trailing zeros removed |
| `deg` | `.1000100101.` | `deg` | `ℚ[i][x] → ℤ` | the degree (the zero polynomial has degree −1) |
| `lc` | `.1000100110.` | `lc` | `(𝔏 ℤ) → ℤ`<br>`(𝔏 ℚ) → ℚ`<br>`(𝔏 ℤ[i]) → ℤ[i]`<br>`ℚ[i][x] → ℚ[i]` | the leading coefficient (0 for the zero polynomial) |
| `coeff` | `.1000100111.` | `coeff` | `(𝔏 ℤ) → ℕ → ℤ`<br>`(𝔏 ℚ) → ℕ → ℚ`<br>`(𝔏 ℤ[i]) → ℕ → ℤ[i]`<br>`ℚ[i][x] → ℕ → ℚ[i]` | coeff(p, k): the coefficient of xᵏ (0 beyond the degree) |
| `polyx` | `.1000101000.` | `polyx` | `(𝔏 ℤ)` | the polynomial x |
| `monomial` | `.1000101001.` | `monomial` | `ℤ → ℕ → (𝔏 ℤ)`<br>`ℚ → ℕ → (𝔏 ℚ)`<br>`ℤ[i] → ℕ → (𝔏 ℤ[i])`<br>`ℚ[i] → ℕ → ℚ[i][x]` | monomial(c, n) = c·xⁿ |
| `polyadd` | `.1000101010.` | `polyadd` | `(𝔏 ℤ) → (𝔏 ℤ) → (𝔏 ℤ)`<br>`(𝔏 ℚ) → (𝔏 ℚ) → (𝔏 ℚ)`<br>`(𝔏 ℤ[i]) → (𝔏 ℤ[i]) → (𝔏 ℤ[i])`<br>`ℚ[i][x] → ℚ[i][x] → ℚ[i][x]` | sum of two polynomials |
| `polysub` | `.1000101011.` | `polysub` | `(𝔏 ℤ) → (𝔏 ℤ) → (𝔏 ℤ)`<br>`(𝔏 ℚ) → (𝔏 ℚ) → (𝔏 ℚ)`<br>`(𝔏 ℤ[i]) → (𝔏 ℤ[i]) → (𝔏 ℤ[i])`<br>`ℚ[i][x] → ℚ[i][x] → ℚ[i][x]` | difference of two polynomials |
| `polyneg` | `.1000101100.` | `polyneg` | `(𝔏 ℤ) → (𝔏 ℤ)`<br>`(𝔏 ℚ) → (𝔏 ℚ)`<br>`(𝔏 ℤ[i]) → (𝔏 ℤ[i])`<br>`ℚ[i][x] → ℚ[i][x]` | negated polynomial |
| `polyscale` | `.1000101101.` | `polyscale` | `ℤ → (𝔏 ℤ) → (𝔏 ℤ)`<br>`ℚ → (𝔏 ℚ) → (𝔏 ℚ)`<br>`ℤ[i] → (𝔏 ℤ[i]) → (𝔏 ℤ[i])`<br>`ℚ[i] → ℚ[i][x] → ℚ[i][x]` | polyscale(c, p) = c·p |
| `polymul` | `.1000101110.` | `polymul` | `(𝔏 ℤ) → (𝔏 ℤ) → (𝔏 ℤ)`<br>`(𝔏 ℚ) → (𝔏 ℚ) → (𝔏 ℚ)`<br>`(𝔏 ℤ[i]) → (𝔏 ℤ[i]) → (𝔏 ℤ[i])`<br>`ℚ[i][x] → ℚ[i][x] → ℚ[i][x]` | product of two polynomials (schoolbook, one reduction per coefficient) |
| `polypow` | `.1000101111.` | `polypow` | `(𝔏 ℤ) → ℕ → (𝔏 ℤ)`<br>`(𝔏 ℚ) → ℕ → (𝔏 ℚ)`<br>`(𝔏 ℤ[i]) → ℕ → (𝔏 ℤ[i])`<br>`ℚ[i][x] → ℕ → ℚ[i][x]` | polypow(p, n) = pⁿ (by squaring; p⁰ = 1) |
| `polydivmod` | `.1000110000.` | `polydivmod` | `(𝔏 ℚ) → (𝔏 ℚ) → (𝔓 (𝔏 ℚ) (𝔏 ℚ))`<br>`ℚ[i][x] → ℚ[i][x] → (𝔓 ℚ[i][x] ℚ[i][x])` | polydivmod(p, q) = (quotient, remainder), deg r < deg q;  polydivmod(p, 0) = (0, p) |
| `polyquo` | `.1000110001.` | `polyquo` | `(𝔏 ℚ) → (𝔏 ℚ) → (𝔏 ℚ)`<br>`ℚ[i][x] → ℚ[i][x] → ℚ[i][x]` | quotient of the division with remainder (0 for division by 0) |
| `polyrem` | `.1000110010.` | `polyrem` | `(𝔏 ℚ) → (𝔏 ℚ) → (𝔏 ℚ)`<br>`ℚ[i][x] → ℚ[i][x] → ℚ[i][x]` | remainder of the division with remainder (p itself for division by 0) |
| `polypowmod` | `.1000110011.` | `polypowmod` | `(𝔏 ℚ) → ℕ → (𝔏 ℚ) → (𝔏 ℚ)`<br>`ℚ[i][x] → ℕ → ℚ[i][x] → ℚ[i][x]` | polypowmod(p, n, m) = pⁿ mod m (squaring, reduced at every step; m = 0: pⁿ) |
| `polyeq` | `.1000110100.` | `polyeq` | `ℚ[i][x] → ℚ[i][x] → 𝔹` | equality of polynomials (as values: trailing zeros and non-canonical coefficients do not matter) |
| `polyeval` | `.1000110101.` | `polyeval` | `(𝔏 ℕ) → ℕ → ℕ`<br>`(𝔏 ℤ) → ℤ → ℤ`<br>`(𝔏 ℚ) → ℚ → ℚ`<br>`(𝔏 ℤ[i]) → ℤ[i] → ℤ[i]`<br>`ℚ[i][x] → ℚ[i] → ℚ[i]` | polyeval(p, z) = p(z) by Horner's rule |
| `polyevalmany` | `.1000110110.` | `polyevalmany` | `(𝔏 ℚ) → (𝔏 ℚ) → (𝔏 ℚ)`<br>`ℚ[i][x] → (𝔏 ℚ[i]) → (𝔏 ℚ[i])` | polyevalmany(p, zs) = the list of the values p(z) (Horner at every point) |
| `polyevalR` | `.1000110111.` | `polyevalR` | `(𝔏 ℚ) → ℝ → ℝ`<br>`ℚ[i][x] → ℝ[i] → ℝ[i]` | polyevalR(p, x) for a lazy x: pointwise, element n is p(xₙ) (it converges to p(x); |p(xₙ) − p(x)| ≤ L·|xₙ − x|) |
| `polycompose` | `.1000111000.` | `polycompose` | `(𝔏 ℤ) → (𝔏 ℤ) → (𝔏 ℤ)`<br>`(𝔏 ℚ) → (𝔏 ℚ) → (𝔏 ℚ)`<br>`(𝔏 ℤ[i]) → (𝔏 ℤ[i]) → (𝔏 ℤ[i])`<br>`ℚ[i][x] → ℚ[i][x] → ℚ[i][x]` | polycompose(p, q) = p(q(x)) (Horner in polynomials) |
| `polyshift` | `.1000111001.` | `polyshift` | `(𝔏 ℤ) → ℤ → (𝔏 ℤ)`<br>`(𝔏 ℚ) → ℚ → (𝔏 ℚ)`<br>`(𝔏 ℤ[i]) → ℤ[i] → (𝔏 ℤ[i])`<br>`ℚ[i][x] → ℚ[i] → ℚ[i][x]` | polyshift(p, a) = p(x + a) |
| `polyderiv` | `.1000111010.` | `polyderiv` | `(𝔏 ℤ) → (𝔏 ℤ)`<br>`(𝔏 ℚ) → (𝔏 ℚ)`<br>`(𝔏 ℤ[i]) → (𝔏 ℤ[i])`<br>`ℚ[i][x] → ℚ[i][x]` | the derivative |
| `polyinteg` | `.1000111100.` | `polyinteg` | `(𝔏 ℚ) → (𝔏 ℚ)`<br>`ℚ[i][x] → ℚ[i][x]` | the antiderivative with constant term 0 |
| `polyconj` | `.1000111101.` | `polyconj` | `ℚ[i][x] → ℚ[i][x]` | the polynomial with conjugated coefficients |
| `polymonic` | `.1000111110.` | `polymonic` | `(𝔏 ℚ) → (𝔏 ℚ)`<br>`ℚ[i][x] → ℚ[i][x]` | the monic multiple (leading coefficient 1; 0 stays 0) |
| `polygcd` | `.1000111111.` | `polygcd` | `(𝔏 ℚ) → (𝔏 ℚ) → (𝔏 ℚ)`<br>`ℚ[i][x] → ℚ[i][x] → ℚ[i][x]` | the monic greatest common divisor (fraction-free primitive remainder sequence over ℤ, or over ℤ[i] for non-real coefficients); gcd(0, 0) = 0 |
| `polyegcd` | `.1001000000.` | `polyegcd` | `(𝔏 ℚ) → (𝔏 ℚ) → (𝔓 (𝔏 ℚ) (𝔓 (𝔏 ℚ) (𝔏 ℚ)))`<br>`ℚ[i][x] → ℚ[i][x] → (𝔓 ℚ[i][x] (𝔓 ℚ[i][x] ℚ[i][x]))` | polyegcd(p, q) = (g, (s, t)) with s·p + t·q = g = polygcd(p, q) (fraction-free: the extended subresultant sequence over ℤ or ℤ[i]); (0, (0, 0)) for p = q = 0 |
| `polylcm` | `.1001000010.` | `polylcm` | `(𝔏 ℚ) → (𝔏 ℚ) → (𝔏 ℚ)`<br>`ℚ[i][x] → ℚ[i][x] → ℚ[i][x]` | the monic least common multiple (0 if either is 0) |
| `polycontent` | `.1001001000.` | `polycontent` | `(𝔏 ℚ) → ℚ` | the content: a positive rational c with p = ±c·polyprimitive(p) (0 for the zero polynomial) |
| `polyprimitive` | `.1001001001.` | `polyprimitive` | `(𝔏 ℚ) → (𝔏 ℤ)` | the primitive part: coprime integer coefficients, positive leading coefficient |
| `sqfree` | `.1001101000.` | `sqfree` | `(𝔏 ℚ) → (𝔏 ℚ)`<br>`ℚ[i][x] → ℚ[i][x]` | the square-free part p / gcd(p, p′), monic (0 stays 0) |
| `sqfreefactor` | `.1001101011.` | `sqfreefactor` | `(𝔏 ℚ) → (𝔏 (𝔓 (𝔏 ℚ) ℕ))`<br>`ℚ[i][x] → (𝔏 (𝔓 ℚ[i][x] ℕ))` | Yun's square-free factorisation: pairs (factor, multiplicity), factors monic, square-free, coprime; p = lc·Π fᵏ |
| `resultant` | `.1001101101.` | `resultant` | `(𝔏 ℤ) → (𝔏 ℤ) → ℤ`<br>`(𝔏 ℚ) → (𝔏 ℚ) → ℚ`<br>`(𝔏 ℤ[i]) → (𝔏 ℤ[i]) → ℤ[i]`<br>`ℚ[i][x] → ℚ[i][x] → ℚ[i]` | the resultant Res(p, q) (subresultant algorithm on integer polynomials over ℤ or ℤ[i], fraction-free; 0 if either is 0; Res of two non-zero constants is 1) |
| `discriminant` | `.1001101110.` | `disc` | `(𝔏 ℤ) → ℤ`<br>`(𝔏 ℚ) → ℚ`<br>`(𝔏 ℤ[i]) → ℤ[i]`<br>`ℚ[i][x] → ℚ[i]` | the discriminant (−1)^(n(n−1)/2)·Res(p, p′)/lc(p); 1 for degree 1, 0 for a constant |
| `sturm` | `.1001110111.` | `sturm` | `(𝔏 ℚ) → (𝔏 (𝔏 ℤ))` | the Sturm sequence p, p′, −rem(p, p′), …, each scaled by a positive factor to a primitive integer polynomial |
| `nrealroots` | `.1001111000.` | `nrealroots` | `(𝔏 ℚ) → ℕ` | the number of distinct real roots (Sturm: V(−∞) − V(+∞)); 0 for the zero polynomial |
| `countroots` | `.1001111001.` | `countroots` | `(𝔏 ℚ) → ℚ → ℚ → ℕ` | countroots(p, a, b): the number of distinct real roots in (a, b] (Sturm on the square-free part); 0 if a ≥ b or p = 0 |
| `isolate` | `.1010000011.` | `isolate` | `(𝔏 ℚ) → (𝔏 (𝔓 ℚ ℚ))` | isolating intervals of the distinct real roots, sorted: pairs (a, b), a < b, one root in (a, b), none at b — or (r, r) for a rational root r met exactly |
| `refine` | `.1010000111.` | `refine` | `(𝔏 ℚ) → ℚ → ℚ → ℕ → (𝔓 ℚ ℚ)` | refine(p, a, b, n): bisect the interval (a, b] isolating one real root of p until its width is ≤ 2⁻ⁿ (a root hit exactly gives (r, r)); (a, b) unchanged if (a, b] does not contain exactly one distinct root |
| `root` | `.1010001011.` | `root` | `(𝔏 ℚ) → ℕ → ℝ` | root(p, k): the k-th distinct real root of p in increasing order (k ≥ 1) as a lazy real, element n within 2⁻ⁿ; 0 if there is no such root |
| `realroots` | `.1010001100.` | `realroots` | `(𝔏 ℚ) → (𝔏 ℝ)` | all distinct real roots as lazy reals, in increasing order (element n within 2⁻ⁿ) |
| `signat` | `.1010010000.` | `signat` | `(𝔏 ℚ) → (𝔏 ℚ) → ℚ → ℚ → ℤ` | signat(q, p, a, b): the sign −1/0/1 of q at the root of p isolated by (a, b] (exact: gcd and Sturm counts decide q(root) = 0); a = b stands for the rational root a; 0 if (a, b] does not isolate one root of p (or p(a) ≠ 0 for a = b) |
| `ratroots` | `.1010110001.` | `ratroots` | `ℚ[i][x] → (𝔏 ℚ[i])` | the distinct roots of p in ℚ(i), sorted by (Re, Im): exact (Sturm isolation + aₙ·r ∈ ℤ for the rational ones, positive Kronecker quadratics for the non-real ones; non-real coefficients: the rational root theorem in ℤ[i] over Gaussian divisors of P(0) and lc P); [] for p = 0 |
| `polyfactor` | `.1011011111.` | `polyfactor` | `(𝔏 ℚ) → (𝔓 ℚ (𝔏 (𝔓 (𝔏 ℤ) ℕ)))` | complete factorisation over ℚ: (c, [(f, k)]) with p = c·Π fᵏ, every f irreducible, primitive, with positive leading coefficient (Yun + rational roots + Zassenhaus: distinct-degree factorisation mod three small primes with a degree sieve, Cantor–Zassenhaus splitting, Hensel lifting, recombination of subsets — exponential only in the number of modular factors) |
| `isirreducible` | `.1011100000.` | `isirreducible` | `(𝔏 ℚ) → 𝔹` | irreducible over ℚ (degree ≥ 1 and no factorisation; constants are not irreducible) |
| `interpolate` | `.1011100110.` | `interpolate` | `(𝔏 ℚ) → (𝔏 ℚ) → (𝔏 ℚ)`<br>`(𝔏 ℚ[i]) → (𝔏 ℚ[i]) → ℚ[i][x]` | interpolate(xs, ys): the polynomial of degree < n through the n points (xⱼ, yⱼ) (Newton's divided differences; a repeated node is ignored) |
| `polyfromroots` | `.1011100111.` | `polyfromroots` | `(𝔏 ℤ) → (𝔏 ℤ)`<br>`(𝔏 ℚ) → (𝔏 ℚ)`<br>`(𝔏 ℤ[i]) → (𝔏 ℤ[i])`<br>`(𝔏 ℚ[i]) → ℚ[i][x]` | polyfromroots(rs) = Π (x − r)  (1 for the empty list) |
| `cyclotomic` | `.1011101010.` | `cyclotomic` | `ℕ → (𝔏 ℤ)` | the cyclotomic polynomial Φₙ (cyclotomic(0) = 1) |
| `chebyshevT` | `.1011101101.` | `chebyshevT` | `ℕ → (𝔏 ℤ)` | the Chebyshev polynomial Tₙ (T₀ = 1, T₁ = x, Tₙ₊₁ = 2x·Tₙ − Tₙ₋₁) |
| `chebyshevU` | `.1011101110.` | `chebyshevU` | `ℕ → (𝔏 ℤ)` | the Chebyshev polynomial of the second kind Uₙ (U₀ = 1, U₁ = 2x, same recurrence) |
| `legendreP` | `.1011101111.` | `legendreP` | `ℕ → (𝔏 ℚ)` | the Legendre polynomial Pₙ ((n+1)Pₙ₊₁ = (2n+1)x·Pₙ − n·Pₙ₋₁) |
| `hermiteH` | `.1011110000.` | `hermiteH` | `ℕ → (𝔏 ℤ)` | the (physicists') Hermite polynomial Hₙ (H₀ = 1, H₁ = 2x, Hₙ₊₁ = 2x·Hₙ − 2n·Hₙ₋₁) |
| `laguerreL` | `.1011110001.` | `laguerreL` | `ℕ → (𝔏 ℚ)` | the Laguerre polynomial Lₙ ((n+1)Lₙ₊₁ = (2n+1−x)·Lₙ − n·Lₙ₋₁) |
| `companion` | `.1011110010.` | `companion` | `(𝔏 ℚ) → (𝔏 (𝔏 ℚ))`<br>`ℚ[i][x] → (𝔏 (𝔏 ℚ[i]))` | the companion matrix (list of rows: ones below the diagonal, last column −c₀ … −cₙ₋₁) of the monic multiple of p: its characteristic polynomial is polymonic(p); [] for degree ≤ 0 |
| `polystr` | `.1011110110.` | `polystr` | `ℚ[i][x] → 𝕊` | the polynomial in human notation, highest degree first: "x^2 - 2*x + 1", "(1 + i)*x + 3", "0" |
| `croots` | `.1100000001.` | `croots` | `ℚ[i][x] → (𝔏 ℝ[i])` | all complex roots with multiplicity, as lazy complex numbers (numerical: Weierstrass/Durand–Kerner iteration in fixed point on Yun's square-free factors, simple roots first; element n within about 2⁻ⁿ once converged, see lib/poly.imo) |

### Functions of a complex variable: elementary functions with principal branches, special functions, constants (`lib/complex.imo`)

| spec | bin | human | class | meaning |
|:--:|:--|:--|:--|:--|
| `𝜋` | `.11010110001.` | `Pi` | `ℝ` | π = 3.14159…, by Machin's formula 16·atan(1/5) − 4·atan(1/239); element n is within 2⁻ⁿ |
| `ℯ` | `.11010110010.` | `E` | `ℝ` | Euler's number e = 2.71828…; element n is within 2⁻ⁿ |
| `logc` | `.11010110011.` | `Log` | `ℚ[i] → ℝ[i]` | principal logarithm log z = log|z| + i·arg z, Im in (−π, π] (log(−x) = log x + iπ); log 0 = 0; element n within 2⁻ⁿ |
| `logcᴿ` | `.11010110100.` | `log`, `Log` | `ℝ[i] → ℝ[i]` | principal logarithm of a lazy argument (through the diagonal ⟐; converges off the negative real axis) |
| `logb` | `.11010110101.` | `logb` | `ℚ[i] → ℚ[i] → ℝ[i]` | logarithm to base b: logb(b, z) = log z / log b (principal logs); 0 when b is 0 or 1 |
| `log₁p` | `.11010110110.` | `log1p` | `ℚ[i] → ℝ[i]` | log(1 + z) (principal); 0 at z = −1 |
| `log₁pᴿ` | `.11010110111.` | `log1p` | `ℝ[i] → ℝ[i]` | log(1 + z) of a lazy argument |
| `expm₁` | `.11010111000.` | `expm1` | `ℚ → ℝ`<br>`ℚ[i] → ℝ[i]` | eᶻ − 1 (absolute error: element n is within 2⁻ⁿ) |
| `expm₁ᴿ` | `.11010111001.` | `expm1` | `ℝ → ℝ`<br>`ℝ[i] → ℝ[i]` | eᶻ − 1 of a lazy argument |
| `pow` | `.11010111010.` | `pow` | `ℚ[i] → ℚ[i] → ℝ[i]` | principal power z^w = e^(w·log z); exact (a constant stream) for an integer w; 0^w = 0 for w ≠ 0, 0⁰ = 1 |
| `powᴿ` | `.11010111100.` | `pow` | `ℝ[i] → ℝ[i] → ℝ[i]` | principal power of lazy arguments (element n of pow(xₙ, yₙ)) |
| `nthroot` | `.11010111110.` | `nthroot` | `ℚ[i] → ℤ → ℝ[i]` | principal n-th root z^(1/n) = e^(log z / n) (n may be negative); 0 for z = 0 or n = 0 |
| `cbrt` | `.11010111111.` | `cbrt` | `ℚ → ℝ`<br>`ℚ[i] → ℝ[i]` | cube root: the real root of a real x (cbrt(−8) = −2), the principal root e^(log z / 3) of a non-real z |
| `cbrtᴿ` | `.11011000000.` | `cbrt` | `ℝ → ℝ`<br>`ℝ[i] → ℝ[i]` | cube root of a lazy argument |
| `rootsofunity` | `.11011000010.` | `rootsofunity` | `ℤ → (𝔏 ℝ[i])` | the n-th roots of unity e^(2πik/n), k = 0 … n − 1 (empty for n ≤ 0) |
| `arg` | `.11011000011.` | `arg` | `ℚ[i] → ℝ` | principal argument of z, in (−π, π]; arg 0 = 0 |
| `argᴿ` | `.11011000100.` | `arg` | `ℝ[i] → ℝ` | principal argument of a lazy argument |
| `atan2` | `.11011000101.` | `atan2` | `ℚ → ℚ → ℝ` | atan2(y, x): the angle of the point (x, y), in (−π, π]; atan2(0, 0) = 0 |
| `cis` | `.11011000110.` | `cis` | `ℚ → ℝ[i]`<br>`ℚ[i] → ℝ[i]` | cis t = cos t + i·sin t = e^(it) |
| `cisᴿ` | `.11011000111.` | `cis` | `ℝ[i] → ℝ[i]` | e^(it) of a lazy argument |
| `polar` | `.11011001000.` | `polar` | `ℚ → ℚ → ℝ[i]`<br>`ℚ[i] → ℚ[i] → ℝ[i]` | polar(r, t) = r·e^(it) |
| `csgn` | `.11011001001.` | `csgn` | `ℚ[i] → ℝ[i]` | complex sign z/|z|; 0 at 0 |
| `csgnᴿ` | `.11011001010.` | `csgn` | `ℝ[i] → ℝ[i]` | z/|z| of a lazy argument |
| `hypot` | `.11011001011.` | `hypot` | `ℚ → ℚ → ℝ`<br>`ℚ[i] → ℚ[i] → ℝ` | hypot(x, y) = √(x² + y²) (for complex arguments √(|x|² + |y|²)) |
| `cot` | `.11011001111.` | `cot` | `ℚ → ℝ`<br>`ℚ[i] → ℝ[i]` | cotangent cos z / sin z = i·(e^(2iz) + 1)/(e^(2iz) − 1); cot 0 = 0 (pole) |
| `cotᴿ` | `.11011010000.` | `cot` | `ℝ → ℝ`<br>`ℝ[i] → ℝ[i]` | cotangent of a lazy argument |
| `sec` | `.11011010001.` | `sec` | `ℚ → ℝ`<br>`ℚ[i] → ℝ[i]` | secant 1/cos z |
| `secᴿ` | `.11011010010.` | `sec` | `ℝ → ℝ`<br>`ℝ[i] → ℝ[i]` | secant of a lazy argument |
| `csc` | `.11011010011.` | `csc` | `ℚ → ℝ`<br>`ℚ[i] → ℝ[i]` | cosecant 1/sin z; csc 0 = 0 (pole) |
| `cscᴿ` | `.11011010100.` | `csc` | `ℝ → ℝ`<br>`ℝ[i] → ℝ[i]` | cosecant of a lazy argument |
| `tanᴿ` | `.11011010101.` | `tan` | `ℝ → ℝ`<br>`ℝ[i] → ℝ[i]` | tangent of a lazy argument (the series quotient of lib/real.imo through the diagonal) |
| `coth` | `.11011011000.` | `coth` | `ℚ → ℝ`<br>`ℚ[i] → ℝ[i]` | hyperbolic cotangent cosh z / sinh z = 1 + 2/(e^(2z) − 1); coth 0 = 0 (pole) |
| `cothᴿ` | `.11011011001.` | `coth` | `ℝ → ℝ`<br>`ℝ[i] → ℝ[i]` | hyperbolic cotangent of a lazy argument |
| `sech` | `.11011011010.` | `sech` | `ℚ → ℝ`<br>`ℚ[i] → ℝ[i]` | hyperbolic secant 1/cosh z |
| `sechᴿ` | `.11011011011.` | `sech` | `ℝ → ℝ`<br>`ℝ[i] → ℝ[i]` | hyperbolic secant of a lazy argument |
| `csch` | `.11011011100.` | `csch` | `ℚ → ℝ`<br>`ℚ[i] → ℝ[i]` | hyperbolic cosecant 1/sinh z; csch 0 = 0 (pole) |
| `cschᴿ` | `.11011011101.` | `csch` | `ℝ → ℝ`<br>`ℝ[i] → ℝ[i]` | hyperbolic cosecant of a lazy argument |
| `sinhᴿ` | `.11011011110.` | `sinh` | `ℝ → ℝ`<br>`ℝ[i] → ℝ[i]` | hyperbolic sine of a lazy argument (the series of lib/real.imo through the diagonal) |
| `coshᴿ` | `.11011011111.` | `cosh` | `ℝ → ℝ`<br>`ℝ[i] → ℝ[i]` | hyperbolic cosine of a lazy argument |
| `tanhᴿ` | `.11011100000.` | `tanh` | `ℝ → ℝ`<br>`ℝ[i] → ℝ[i]` | hyperbolic tangent of a lazy argument |
| `sinc` | `.11011100001.` | `sinc` | `ℚ → ℝ`<br>`ℚ[i] → ℝ[i]` | sinc z = sin z / z, sinc 0 = 1 (unnormalised) |
| `sincᴿ` | `.11011100010.` | `sinc` | `ℝ → ℝ`<br>`ℝ[i] → ℝ[i]` | sinc of a lazy argument |
| `asinh` | `.11011101101.` | `asinh` | `ℚ → ℝ`<br>`ℚ[i] → ℝ[i]` | inverse hyperbolic sine (principal; cuts on the imaginary axis beyond ±i, as in cmath) |
| `asinhᴿ` | `.11011101110.` | `asinh` | `ℝ → ℝ`<br>`ℝ[i] → ℝ[i]` | inverse hyperbolic sine of a lazy argument |
| `asin` | `.11011101111.` | `asin` | `ℚ[i] → ℝ[i]` | inverse sine (principal; cuts (−∞, −1) and (1, ∞) as in cmath: asin x = sgn x·π/2 + i·acosh|x| there) |
| `asinᴿ` | `.11011110000.` | `asin` | `ℝ[i] → ℝ[i]` | inverse sine of a lazy argument |
| `acos` | `.11011110001.` | `acos` | `ℚ[i] → ℝ[i]` | inverse cosine (principal; cuts as asin: acos x = −i·acosh x for x > 1, π − i·acosh|x| for x < −1) |
| `acosᴿ` | `.11011110010.` | `acos` | `ℝ[i] → ℝ[i]` | inverse cosine of a lazy argument |
| `atanc` | `.11011110011.` | `atan` | `ℚ[i] → ℝ[i]` | inverse tangent of a complex z (principal; cuts on the imaginary axis beyond ±i, as in cmath); 0 at the poles ±i |
| `atancᴿ` | `.11011110100.` | `atan` | `ℝ[i] → ℝ[i]` | inverse tangent of a lazy complex argument |
| `acot` | `.11011110101.` | `acot` | `ℚ → ℝ`<br>`ℚ[i] → ℝ[i]` | inverse cotangent atan(1/z) (principal; acot 0 = π/2; 0 at the poles ±i) |
| `acotᴿ` | `.11011110110.` | `acot` | `ℝ → ℝ`<br>`ℝ[i] → ℝ[i]` | inverse cotangent of a lazy argument |
| `asec` | `.11011110111.` | `asec` | `ℚ[i] → ℝ[i]` | inverse secant acos(1/z); 0 at z = 0 (pole) |
| `asecᴿ` | `.11011111000.` | `asec` | `ℝ[i] → ℝ[i]` | inverse secant of a lazy argument |
| `acsc` | `.11011111001.` | `acsc` | `ℚ[i] → ℝ[i]` | inverse cosecant asin(1/z); 0 at z = 0 (pole) |
| `acscᴿ` | `.11011111010.` | `acsc` | `ℝ[i] → ℝ[i]` | inverse cosecant of a lazy argument |
| `acosh` | `.11011111011.` | `acosh` | `ℚ[i] → ℝ[i]` | inverse hyperbolic cosine (principal; cut (−∞, 1) as in cmath: acosh x = i·acos x on [−1, 1), acosh|x| + iπ below −1) |
| `acoshᴿ` | `.11011111100.` | `acosh` | `ℝ[i] → ℝ[i]` | inverse hyperbolic cosine of a lazy argument |
| `atanh` | `.11011111101.` | `atanh` | `ℚ[i] → ℝ[i]` | inverse hyperbolic tangent (principal; cuts (−∞, −1) and (1, ∞), value with Im = +π/2 there, as in cmath); 0 at ±1 |
| `atanhᴿ` | `.11011111110.` | `atanh` | `ℝ[i] → ℝ[i]` | inverse hyperbolic tangent of a lazy argument |
| `acoth` | `.11011111111.` | `acoth` | `ℚ[i] → ℝ[i]` | inverse hyperbolic cotangent atanh(1/z) = ¼·log(|z + 1|²/|z − 1|²) + i·½·atan2(−2y, |z|² − 1); acoth 0 = iπ/2; 0 at ±1 |
| `acothᴿ` | `.11100000000.` | `acoth` | `ℝ[i] → ℝ[i]` | inverse hyperbolic cotangent of a lazy argument |
| `asech` | `.11100000001.` | `asech` | `ℚ[i] → ℝ[i]` | inverse hyperbolic secant acosh(1/z); 0 at z = 0 (pole) |
| `asechᴿ` | `.11100000010.` | `asech` | `ℝ[i] → ℝ[i]` | inverse hyperbolic secant of a lazy argument |
| `acsch` | `.11100000011.` | `acsch` | `ℚ → ℝ`<br>`ℚ[i] → ℝ[i]` | inverse hyperbolic cosecant asinh(1/z); 0 at z = 0 (pole) |
| `acschᴿ` | `.11100000100.` | `acsch` | `ℝ → ℝ`<br>`ℝ[i] → ℝ[i]` | inverse hyperbolic cosecant of a lazy argument |
| `𝛾` | `.11100100011.` | `EulerGamma` | `ℝ` | Euler's constant γ = 0.57721…, as −ψ(1) (asymptotic series of the digamma function after a shift); element n is within 2⁻ⁿ |
| `Catalan` | `.11100100100.` | `Catalan` | `ℝ` | Catalan's constant G = Σ (−1)ᵏ/(2k + 1)² = 0.91596…, by Ramanujan's series; element n is within 2⁻ⁿ |
| `absc` | `.11101010011.` | `abs` | `ℚ[i] → ℝ` | modulus |z| = √(x² + y²) of an exact complex number; element n within 2⁻ⁿ |
| `Γ` | `.11101010100.` | `gamma` | `ℚ → ℝ`<br>`ℚ[i] → ℝ[i]` | gamma function Γ(z): Stirling's series (exact Bernoulli numbers, remainder ≤ first omitted term) after the shift Γ(z) = Γ(z + N)/(z(z + 1)⋯(z + N − 1)); 0 at the poles 0, −1, −2, …; element n within 2⁻ⁿ; the cost grows with |z| |
| `Γᴿ` | `.11101010101.` | `gamma` | `ℝ → ℝ`<br>`ℝ[i] → ℝ[i]` | gamma function of a lazy argument (through the diagonal; converges away from the poles) |
| `lgamma` | `.11101010110.` | `lgamma` | `ℚ → ℝ` | log|Γ(x)| of a real x (as C's lgamma): Stirling's series after a shift; 0 at the poles; element n within 2⁻ⁿ |
| `digamma` | `.11101010111.` | `digamma` | `ℚ → ℝ`<br>`ℚ[i] → ℝ[i]` | digamma function ψ(z) = Γ′(z)/Γ(z): asymptotic series after the shift ψ(z) = ψ(z + N) − Σ 1/(z + j); 0 at the poles; element n within 2⁻ⁿ |
| `beta` | `.11101011000.` | `beta` | `ℚ → ℚ → ℝ`<br>`ℚ[i] → ℚ[i] → ℝ[i]` | beta function B(a, b) = Γ(a)Γ(b)/Γ(a + b) = e^(log Γ(a) + log Γ(b) − log Γ(a + b)) (one exponential); 0 when a or b is a pole of Γ, and when a + b is one (1/Γ(a + b) = 0); element n within 2⁻ⁿ |
| `erf` | `.11101011001.` | `erf` | `ℚ → ℝ`<br>`ℚ[i] → ℝ[i]` | error function erf z = (2/√π)·Σ (−1)ᵏ z^(2k+1)/(k!(2k + 1)) (all terms carried at the precision the largest one needs); for real |x| ≥ 1 with x² ≥ 0.7n element n is ±1 (erfc|x| < e^(−x²)); element n within 2⁻ⁿ; the cost grows with |z|² |
| `erfᴿ` | `.11101011010.` | `erf` | `ℝ → ℝ`<br>`ℝ[i] → ℝ[i]` | error function of a lazy argument |
| `erfc` | `.11101011011.` | `erfc` | `ℚ → ℝ`<br>`ℚ[i] → ℝ[i]` | complementary error function 1 − erf z (absolute error: element n within 2⁻ⁿ) |
| `erfcᴿ` | `.11101011100.` | `erfc` | `ℝ → ℝ`<br>`ℝ[i] → ℝ[i]` | complementary error function of a lazy argument |
| `zeta` | `.11101011101.` | `zeta` | `ℚ → ℝ`<br>`ℚ[i] → ℝ[i]` | Riemann zeta function ζ(s): Euler–Maclaurin summation (Re s ≥ −8; exact powers for an integer s), the functional equation below; exact at 0 and the negative integers (−B₍ₙ₊₁₎/(n + 1)); ζ(1) = 0 (pole); element n within 2⁻ⁿ; the cost grows with |s| |
| `polylog` | `.11101011110.` | `polylog` | `ℤ → ℚ[i] → ℝ[i]` | polylogarithm Liₛ(z) for an integer s: the rational function z·Aₜ(z)/(1 − z)^(t+1) for s = −t ≤ 0 (Eulerian polynomials, every z ≠ 1), −log(1 − z) for s = 1 (z ≠ 1), Σ zᵏ/kˢ for s ≥ 2 and |z| < 1, ζ(s) at z = 1 and −(1 − 2^(1−s))·ζ(s) at z = −1; 0 elsewhere (|z| ≥ 1) and at the pole z = 1; element n within 2⁻ⁿ |
| `lambertw` | `.11101011111.` | `lambertw` | `ℚ → ℝ` | Lambert W function, principal branch: W(x)·e^W(x) = x for a real x ≥ −1/e (Newton's method with a certified residual bound); 0 for x < −1/e; element n within 2⁻ⁿ |
| `lambertwᴿ` | `.11101100000.` | `lambertw` | `ℝ → ℝ` | Lambert W function of a lazy argument |
| `besselj` | `.11101100001.` | `besselj` | `ℤ → ℚ → ℝ`<br>`ℤ → ℚ[i] → ℝ[i]` | Bessel function of the first kind Jₙ(z) of integer order n (power series; J₋ₙ = (−1)ⁿJₙ); element n within 2⁻ⁿ; the cost grows with |z| |
| `besseli` | `.100001110000.` | `besseli` | `ℤ → ℚ → ℝ`<br>`ℤ → ℚ[i] → ℝ[i]` | modified Bessel function of the first kind Iₙ(z) of integer order n (power series; I₋ₙ = Iₙ); element n within 2⁻ⁿ; the cost grows with |z| |
| `erfi` | `.100001110001.` | `erfi` | `ℚ → ℝ`<br>`ℚ[i] → ℝ[i]` | imaginary error function erfi z = −i·erf(iz) = (2/√π)·Σ z^(2k+1)/(k!(2k + 1)); element n within 2⁻ⁿ; the cost grows with |z|² |
| `agm` | `.11101100010.` | `agm` | `ℚ → ℚ → ℝ` | arithmetic–geometric mean M(a, b) of reals of one sign (M(−a, −b) = −M(a, b)), with outward rounding; 0 when a·b ≤ 0; element n within 2⁻ⁿ |
| `ellipk` | `.11101100011.` | `ellipk` | `ℚ → ℝ` | complete elliptic integral of the first kind K(m) = ∫₀^(π/2) dθ/√(1 − m·sin²θ) (parameter m < 1) = π/(2·M(1, √(1 − m))); 0 for m ≥ 1 (pole at 1); element n within 2⁻ⁿ |
| `ellipe` | `.11101100100.` | `ellipe` | `ℚ → ℝ` | complete elliptic integral of the second kind E(m) = ∫₀^(π/2) √(1 − m·sin²θ) dθ (m ≤ 1) = K(m)·(1 − Σ 2^(n−1)cₙ²) (Gauss' AGM method, outward rounding); E(1) = 1; 0 for m > 1; element n within 2⁻ⁿ |
| `Ei` | `.11101100101.` | `expint` | `ℚ → ℝ` | exponential integral Ei(x) = γ + log|x| + Σ xᵏ/(k·k!) (principal value for x > 0); 0 at x = 0 (pole); element n within 2⁻ⁿ |
| `li` | `.11101100110.` | `li` | `ℚ → ℝ` | logarithmic integral li(x) = Ei(log x) for x > 0 (principal value for x > 1); 0 at x = 1 (pole) and for x ≤ 0; element n within 2⁻ⁿ |
| `Si` | `.11101100111.` | `Si` | `ℚ → ℝ`<br>`ℚ[i] → ℝ[i]` | sine integral Si(z) = ∫₀ᶻ sin t/t dt (power series); element n within 2⁻ⁿ |
| `Siᴿ` | `.11101101000.` | `Si` | `ℝ → ℝ`<br>`ℝ[i] → ℝ[i]` | sine integral of a lazy argument |
| `Ci` | `.11101101001.` | `Ci` | `ℚ[i] → ℝ[i]` | cosine integral Ci(z) = γ + log z + Σ (−1)ᵏ z^(2k)/(2k(2k)!) (principal log: Ci(−x) = Ci(x) + iπ for x > 0); 0 at z = 0 (pole); element n within 2⁻ⁿ |
| `Shi` | `.100001110100.` | `Shi` | `ℚ → ℝ`<br>`ℚ[i] → ℝ[i]` | hyperbolic sine integral Shi(z) = ∫₀ᶻ sinh t/t dt (power series); element n within 2⁻ⁿ; the cost grows with |z| |
| `Chi` | `.100001110101.` | `Chi` | `ℚ[i] → ℝ[i]` | hyperbolic cosine integral Chi(z) = γ + log z + Σ z^(2k)/(2k(2k)!) (principal log); 0 at z = 0 (pole); element n within 2⁻ⁿ |
| `dawson` | `.100001110111.` | `dawson` | `ℚ → ℝ`<br>`ℚ[i] → ℝ[i]` | Dawson's integral D(z) = e^(−z²)·∫₀ᶻ e^(t²) dt = (√π/2)·e^(−z²)·erfi(z) (power series); element n within 2⁻ⁿ; the cost grows with |z|² |

### Number theory over ℤ and ℤ[i] (`lib/numtheory.imo`)

| spec | bin | human | class | meaning |
|:--:|:--|:--|:--|:--|
| `egcd` | `.1100100000.` | `egcd` | `ℤ → ℤ → (𝔓 ℕ (𝔓 ℤ ℤ))`<br>`ℤ[i] → ℤ[i] → (𝔓 ℤ[i] (𝔓 ℤ[i] ℤ[i]))` | Bézout: (g, (s, t)) with s·a + t·b = g = gcd(a, b) ≥ 0 (extended Euclid; egcd(0, 0) = (0, (0, 0))) |
| `modinv` | `.1100100011.` | `modinv` | `ℕ → ℕ → ℕ`<br>`ℤ → ℕ → ℤ`<br>`ℤ[i] → ℤ[i] → ℤ[i]` | the inverse of a modulo n, in [0, n); 0 when gcd(a, n) ≠ 1 (modulo 0: a itself when a = ±1, else 0); on ℤ[i] reduced by rem (0 when not invertible) |
| `powmod` | `.1100100100.` | `powmod` | `ℕ → ℤ → ℕ → ℕ`<br>`ℤ → ℤ → ℕ → ℤ` | aᵉ mod n in [0, n), square and multiply (Montgomery multiplication in base 4 = −(i−1)⁴ for odd n); e < 0 through modinv(a, n) (so 0 when a is not invertible); modulo 0 it is aᵉ in ℤ |
| `islucasprp` | `.1100110010.` | `islucasprp` | `ℤ → 𝔹` | n passes the strong Lucas probable prime test with Selfridge's parameters (D the first of 5, −7, 9, … with (D/n) = −1, P = 1, Q = (1 − D)/4): every prime does; with Miller–Rabin it is the Baillie–PSW test |
| `isprime` | `.1100111001.` | `isprime` | `ℤ → 𝔹` | n is a prime (negative n: false); trial division below 1849, else a gcd with 2·3·…·41 and Miller–Rabin with the bases 2, 3, 5, …, 41, deterministic below ψ₁₃ ≈ 3.3·10²⁴ (A014233); above, all 13 bases and the strong Lucas test (Baillie–PSW: no counterexample is known); about 20 s at 10¹² |
| `nextprime` | `.1100111100.` | `nextprime` | `ℤ → ℕ` | the least prime > n (odd candidates tested with isprime) |
| `prevprime` | `.1100111111.` | `prevprime` | `ℤ → ℕ` | the greatest prime < n; 0 when n ≤ 2 |
| `factor` | `.1101010100.` | `factor` | `ℤ → (𝔏 (𝔓 ℕ ℕ))` | the prime factorisation of |n|: list of (p, e), p ascending; factor(0) = factor(±1) = []; trial division to 47, Miller–Rabin, Brent–Pollard ρ (practical to about 10¹²: a minute or two for a product of two 6-digit primes) |
| `primefactors` | `.1101010101.` | `primefactors` | `ℤ → (𝔏 ℕ)` | the distinct primes dividing |n|, ascending |
| `divisors` | `.1101011000.` | `divisors` | `ℤ → (𝔏 ℕ)` | the positive divisors of |n|, ascending (divisors(0) = []) |
| `numdivisors` | `.1101011001.` | `numdivisors` | `ℤ → ℕ` | τ(n): the number of divisors of |n|  (τ(0) = 0) |
| `sigma` | `.1101011010.` | `sigma` | `ℕ → ℤ → ℕ` | σₖ(n): the sum of the k-th powers of the divisors of |n|, as Π (1 + pᵏ + … + pᵏᵉ)  (σₖ(0) = 0) |
| `totient` | `.1101011011.` | `totient` | `ℤ → ℕ` | Euler's φ(|n|) = Π pᵉ⁻¹(p − 1)  (φ(0) = 0) |
| `carmichael` | `.1101011101.` | `carmichael` | `ℤ → ℕ` | Carmichael's λ(|n|): the exponent of (ℤ/n)ˣ, the lcm of the λ(pᵉ)  (λ(0) = 0, λ(1) = 1) |
| `mobius` | `.1101011110.` | `mobius` | `ℤ → ℤ` | Möbius μ(|n|): 0 when a square divides n, else (−1)^(number of primes)  (μ(0) = 0) |
| `liouville` | `.1101011111.` | `liouville` | `ℤ → ℤ` | Liouville λ(|n|) = (−1)^Ω(n)  (0 for n = 0) |
| `omega` | `.1101100000.` | `omega` | `ℤ → ℕ` | ω(n): the number of distinct primes dividing |n|  (ω(0) = ω(1) = 0) |
| `bigomega` | `.1101100001.` | `bigomega` | `ℤ → ℕ` | Ω(n): the number of prime factors of |n| with multiplicity  (Ω(0) = 0) |
| `radical` | `.1101100010.` | `radical` | `ℤ → ℕ` | rad(n): the product of the distinct primes dividing |n|  (rad(0) = 0, rad(1) = 1) |
| `issquarefree` | `.1101100011.` | `issquarefree` | `ℤ → 𝔹` | no square > 1 divides n  (false for 0) |
| `isperfect` | `.1101100100.` | `isperfect` | `ℤ → 𝔹` | n > 0 and σ₁(n) = 2n |
| `jacobi` | `.1101101001.` | `jacobi` | `ℤ → ℕ → ℤ` | the Jacobi symbol (a/n) for odd n > 0 (binary algorithm with reciprocity); 0 when n is even or 0 |
| `legendre` | `.1101101010.` | `legendre` | `ℤ → ℕ → ℤ` | the Legendre symbol (a/p) ∈ {−1, 0, 1} for an odd prime p (computed as the Jacobi symbol, which it is for any odd p) |
| `kronecker` | `.1101101011.` | `kronecker` | `ℤ → ℤ → ℤ` | the Kronecker symbol (a/n), the extension of the Jacobi symbol to every integer n |
| `eulercriterion` | `.1101101100.` | `eulercriterion` | `ℤ → ℕ → ℤ` | Euler's criterion a^((p−1)/2) mod p, with the residue p − 1 written −1: the Legendre symbol when p is an odd prime (for any n ≥ 1 it is a^⌊(n−1)/2⌋ mod n; 0 for n = 0) |
| `sqrtmod` | `.1101110101.` | `sqrtmod` | `ℤ → ℕ → ℤ` | the least x ≥ 0 with x² ≡ a (mod n), −1 when there is none; Tonelli–Shanks for an odd prime n, a search over x < n otherwise (O(n)); modulo 0 the exact square root |
| `crt` | `.1101110111.` | `crt` | `(𝔏 ℤ) → (𝔏 ℕ) → (𝔓 𝔹 (𝔓 ℕ ℕ))` | Chinese remainder theorem for any moduli (not necessarily coprime): (true, (x, M)) with x ≡ aₖ mod mₖ, 0 ≤ x < M = lcm(mₖ); (false, (0, 0)) when inconsistent; a modulus 0 asks for equality (M = 0); the lists are paired up to the shorter one |
| `ordmod` | `.1101111100.` | `ordmod` | `ℤ → ℕ → ℕ` | the multiplicative order of a modulo n (least k ≥ 1 with aᵏ ≡ 1), 0 when gcd(a, n) ≠ 1; from Carmichael's λ(n); modulo 0: the order in ℤ (1 for 1, 2 for −1, else 0) |
| `primroot` | `.1110000001.` | `primroot` | `ℕ → ℕ` | the least primitive root modulo n (a generator of (ℤ/n)ˣ), 0 when there is none (n not 1, 2, 4, pᵉ, 2pᵉ; also primroot(0) = primroot(1) = 0) |
| `dlog` | `.1110001110.` | `dlog` | `ℤ → ℤ → ℕ → ℤ` | the discrete logarithm: the least x ≥ 0 with aˣ ≡ b (mod n), −1 when there is none (any n, a not necessarily coprime to n); baby-step giant-step, O(√n) steps and memory |
| `quadresidues` | `.1110010000.` | `quadresidues` | `ℕ → (𝔏 ℕ)` | the quadratic residues modulo n: the distinct values x² mod n, ascending (including 0; [] for n = 0) |
| `primes` | `.1110010111.` | `primes` | `ℤ → (𝔏 ℕ)` | all primes ≤ n, ascending (sieve of Eratosthenes on the odd numbers; about n·π(√n) cheap steps) |
| `primepi` | `.1110011000.` | `primepi` | `ℤ → ℕ` | π(n): the number of primes ≤ n (by the sieve) |
| `nthprime` | `.1110011001.` | `nthprime` | `ℕ → ℕ` | the k-th prime (nthprime(1) = 2; nthprime(0) = 0), by sieving up to k·(L + 3) (L = digits of k), a bound for pₖ |
| `fib` | `.1110011100.` | `fib` | `ℤ → ℤ`<br>`ℕ → ℕ` | the Fibonacci number F(n) (fast doubling); F(−n) = (−1)ⁿ⁺¹F(n) |
| `lucas` | `.1110011101.` | `lucas` | `ℤ → ℤ`<br>`ℕ → ℕ` | the Lucas number L(n) = 2F(n+1) − F(n) (fast doubling); L(−n) = (−1)ⁿL(n) |
| `catalan` | `.1110011110.` | `catalan` | `ℕ → ℕ` | the Catalan number C(n) = (2n choose n)/(n + 1) |
| `bell` | `.1110100001.` | `bell` | `ℕ → ℕ` | the Bell number Bₙ (set partitions of n elements), by the Bell triangle: O(n²) additions |
| `stirling₁` | `.1110100110.` | `stirling1` | `ℕ → ℕ → ℤ` | the signed Stirling number of the first kind s(n, k) (coefficient of xᵏ in x(x−1)…(x−n+1)), by rows: O(n·k) |
| `stirling₂` | `.1110100111.` | `stirling2` | `ℕ → ℕ → ℕ` | the Stirling number of the second kind S(n, k) (partitions of n elements into k blocks), by rows: O(n·k) |
| `partitions` | `.1110101010.` | `partitions` | `ℕ → ℕ` | the partition number p(n), by Euler's pentagonal number recurrence: O(n^1.5) additions |
| `bernoulli` | `.1110110000.` | `bernoulli` | `ℕ → ℚ` | the Bernoulli number Bₙ, exactly, with B₁ = −1/2 (from the integer tangent numbers: O(n²) integer operations) |
| `zetaeven` | `.1110110001.` | `zetaeven` | `ℕ → ℚ` | ζ(2n)/π²ⁿ, an exact rational (ζ(2) = π²/6, ζ(4) = π⁴/90, …; −1/2 for n = 0), from the tangent number Tₙ |
| `harmonic` | `.1110110101.` | `harmonic` | `ℕ → ℚ` | the harmonic number Hₙ = 1 + 1/2 + … + 1/n, exactly, in lowest terms (H₀ = 0) |
| `digitsum` | `.1110110111.` | `digitsum` | `ℤ → ℕ → ℕ` | the sum of the digits of |n| in base b ≥ 2 (base 1: |n|, base 0: 0) |
| `iroot` | `.1110111010.` | `iroot` | `ℕ → ℕ → ℕ` | ⌊n^(1/k)⌋, the integer k-th root (Newton's method from above); iroot(n, 0) = 0 |
| `ispower` | `.1110111100.` | `ispower` | `ℤ → 𝔹` | n = aᵏ for an integer a and some k ≥ 2 (true for 0, 1, −1; a negative n needs an odd k); a k-th root test for every prime k ≤ log₂|n| |
| `contfrac` | `.1110111110.` | `contfrac` | `ℚ → (𝔏 ℤ)` | the continued fraction [a₀; a₁, …, aₖ] of a rational (Euclid with floor quotients; aₖ ≥ 2 unless k = 0) |
| `convergents` | `.1111000001.` | `convergents` | `(𝔏 ℤ) → (𝔏 ℚ)` | the convergents hₖ/kₖ of [a₀; a₁, …] (hₖ = aₖhₖ₋₁ + hₖ₋₂, kₖ = aₖkₖ₋₁ + kₖ₋₂) |
| `cfsqrt` | `.1111000100.` | `cfsqrt` | `ℕ → (𝔓 ℕ (𝔏 ℕ))` | √n = [a₀; a₁, …, aᵣ, a₁, …]: (a₀, the period a₁ … aᵣ); the period is empty when n is a square |
| `pell` | `.1111000101.` | `pell` | `ℕ → (𝔓 ℕ ℕ)` | the fundamental solution (x, y), y > 0 least, of x² − D·y² = 1, from the continued fraction of √D; (1, 0) when D is 0 or a square |
| `gaussfactor` | `.1111001111.` | `gaussfactor` | `ℤ[i] → (𝔓 ℤ[i] (𝔏 (𝔓 ℤ[i] ℕ)))` | z = u·Π πᵉ: (the unit u, the list of (π, e)), π Gaussian primes with Re > 0, Im ≥ 0, by norm then imaginary part; (0, []) for 0. Through the factorisation of N(z) and Gaussian gcds; 1 + i from the trailing zero digits |
| `isgaussprime` | `.1111010010.` | `isgaussprime` | `ℤ[i] → 𝔹` | z is a Gaussian prime: N(z) a prime when Re z·Im z ≠ 0, else |Re z| or |Im z| a prime ≡ 3 (mod 4) |
| `sumtwosquares` | `.1111010111.` | `sumtwosquares` | `ℤ → (𝔏 (𝔓 ℕ ℕ))` | every way to write n = a² + b² with a ≥ b ≥ 0, by increasing b; from the Gaussian factorisation of n ([] when n < 0 or a prime ≡ 3 mod 4 divides n to an odd power) |
| `gaussprimes` | `.1111011001.` | `gaussprimes` | `ℕ → (𝔏 ℤ[i])` | the Gaussian primes of norm ≤ n (normalised: Re > 0, Im ≥ 0), by norm then imaginary part |
| `gcdlist` | `.1111011010.` | `gcdlist` | `(𝔏 ℤ) → ℕ`<br>`(𝔏 ℤ[i]) → ℤ[i]` | the gcd of a list of integers (0 for the empty list); of Gaussian integers, normalised to Re > 0, Im ≥ 0 |
| `lcmlist` | `.1111011100.` | `lcmlist` | `(𝔏 ℤ) → ℕ` | the least common multiple of a list of integers (1 for the empty list, 0 when an element is 0) |
| `issquare` | `.1111011101.` | `issquare` | `ℤ → 𝔹` | n is a perfect square (false for n < 0; through the integer square root) |
| `isprimepower` | `.1111011110.` | `isprimepower` | `ℤ → 𝔹` | n = pᵏ for a prime p and k ≥ 1 (n > 0; from the factorisation) |
| `iscoprime` | `.1111011111.` | `iscoprime` | `ℤ → ℤ → 𝔹`<br>`ℤ[i] → ℤ[i] → 𝔹` | gcd(a, b) = 1; for Gaussian integers: the gcd is a unit |
| `totatives` | `.1111100000.` | `totatives` | `ℕ → (𝔏 ℕ)` | the k in 1 … n with gcd(k, n) = 1, ascending (φ(n) of them; [] for n = 0) |
| `primitiveroots` | `.1111100010.` | `primitiveroots` | `ℕ → (𝔏 ℕ)` | all primitive roots modulo n, ascending: gᵏ mod n for the k ≤ φ(n) prime to φ(n), g = primroot(n); [] when there is none (O(n) products) |
| `ramanujansum` | `.1111100011.` | `ramanujansum` | `ℕ → ℤ → ℤ` | Ramanujan's sum c_q(n) = Σ μ(q/d)·d over the divisors d of gcd(q, n): the sum of the n-th powers of the primitive q-th roots of unity (c₀(n) = 0) |
| `wilson` | `.1111100101.` | `wilson` | `ℤ → 𝔹` | Wilson's theorem as a primality test: n ≥ 2 and (n − 1)! ≡ −1 (mod n), true exactly for the primes (O(n) modular products: a demonstration, not a fast test) |
| `nextgaussprime` | `.1111101000.` | `nextgaussprime` | `ℤ[i] → ℤ[i]` | the next Gaussian prime after z in the order of gaussprimes: the normalised (Re > 0, Im ≥ 0) π with (N(π), Im π) > (N(z), Im z) least |
| `isgausspower` | `.1111101001.` | `isgausspower` | `ℤ[i] → 𝔹` | z = wᵏ for a Gaussian integer w and some k ≥ 2 (true for 0 and the units): with z = u·Π πᵉ, g = gcd of the e has an odd prime factor, or g is even and u = ±1 |

### Rings: ℤ/n, ideals, quotient rings, generic ring algorithms, multivariate polynomials and Gröbner bases (`lib/ring.imo`)

| spec | bin | human | class | meaning |
|:--:|:--|:--|:--|:--|
| `addmod` | `.11101101010.` | `addmod` | `ℤ → ℤ → ℕ → ℕ` | (a + b) mod n, in [0, n)  (n ≥ 1) |
| `submod` | `.11101101011.` | `submod` | `ℤ → ℤ → ℕ → ℕ` | (a − b) mod n, in [0, n) |
| `mulmod` | `.11101101100.` | `mulmod` | `ℤ → ℤ → ℕ → ℕ` | (a · b) mod n, in [0, n) |
| `negmod` | `.11101101101.` | `negmod` | `ℤ → ℕ → ℕ` | (−a) mod n, in [0, n) |
| `zunits` | `.11101101110.` | `zunits` | `ℕ → (𝔏 ℕ)` | the units of ℤ/n: the a in [0, n) with gcd(a, n) = 1, ascending (ℤ/1 is the zero ring: its unit is 0) |
| `zzerodivisors` | `.11101101111.` | `zzerodivisors` | `ℕ → (𝔏 ℕ)` | the zero divisors of ℤ/n: the a in [1, n) with gcd(a, n) > 1, ascending |
| `znilpotents` | `.11101110000.` | `znilpotents` | `ℕ → (𝔏 ℕ)` | the nilpotent elements of ℤ/n: the multiples of rad(n) in [0, n), ascending (the nilradical) |
| `zidempotents` | `.11101110001.` | `zidempotents` | `ℕ → (𝔏 ℕ)` | the idempotents of ℤ/n: the a in [0, n) with a² ≡ a, ascending (2ᵏ of them for k distinct primes) |
| `zideal` | `.11101110010.` | `zideal` | `ℕ → (𝔏 ℤ) → (𝔏 ℕ)` | the ideal of ℤ/n generated by a list of integers: its elements, ascending (the multiples of d = gcd(n, generators)) |
| `zideals` | `.11101110011.` | `zideals` | `ℕ → (𝔏 (𝔏 ℕ))` | all ideals of ℤ/n, one per divisor d of n (the ideal (d)), by increasing d |
| `zmaxideals` | `.11101110100.` | `zmaxideals` | `ℕ → (𝔏 (𝔏 ℕ))` | the maximal ideals of ℤ/n (= the prime ideals): (p) for every prime p dividing n, by increasing p |
| `zprimeideals` | `.11101110101.` | `zprimeideals` | `ℕ → (𝔏 (𝔏 ℕ))` | the prime ideals of ℤ/n: the same as the maximal ideals, as ℤ/n is finite |
| `idealsum` | `.11101110110.` | `idealsum` | `ℤ → ℤ → ℕ` | (a) + (b) = (gcd(a, b)), the ideals of ℤ given by generators |
| `idealintersect` | `.11101110111.` | `idealintersect` | `ℤ → ℤ → ℕ` | (a) ∩ (b) = (lcm(a, b)) |
| `idealproduct` | `.11101111000.` | `idealproduct` | `ℤ → ℤ → ℕ` | (a)(b) = (|ab|) |
| `idealcontains` | `.11101111001.` | `idealcontains` | `ℤ → ℤ → 𝔹` | (a) ⊇ (b), that is a | b  (0 divides only 0) |
| `idealradical` | `.11101111010.` | `idealradical` | `ℤ → ℕ` | the radical of the ideal (n) of ℤ: (rad n) |
| `polyidealsum` | `.11101111011.` | `polyidealsum` | `ℚ[i][x] → ℚ[i][x] → ℚ[i][x]` | (f) + (g) in ℚ[i][x]: the monic gcd (a zero generator is ignored) |
| `polyidealintersect` | `.11101111100.` | `polyidealintersect` | `ℚ[i][x] → ℚ[i][x] → ℚ[i][x]` | (f) ∩ (g): the monic lcm |
| `polyidealproduct` | `.11101111101.` | `polyidealproduct` | `ℚ[i][x] → ℚ[i][x] → ℚ[i][x]` | (f)(g): the monic product |
| `polyidealcontains` | `.11101111110.` | `polyidealcontains` | `ℚ[i][x] → ℚ[i][x] → 𝔹` | (f) ⊇ (g), that is f divides g  (the zero polynomial divides only itself) |
| `polyidealradical` | `.11101111111.` | `polyidealradical` | `ℚ[i][x] → ℚ[i][x]` | the radical of the ideal (f): the square-free part, monic |
| `polyidealgen` | `.11110000000.` | `polyidealgen` | `(𝔏 ℚ[i][x]) → ℚ[i][x]` | the monic generator of the ideal of ℚ[i][x] generated by the polynomials of the list ([] for the zero ideal) |
| `polyidealmember` | `.11110000001.` | `polyidealmember` | `ℚ[i][x] → (𝔏 ℚ[i][x]) → 𝔹` | does p lie in the ideal generated by the polynomials of the list? |
| `qrreduce` | `.11110000010.` | `qrreduce` | `ℚ[i][x] → ℚ[i][x] → ℚ[i][x]` | qrreduce(f, a) = a mod f, the representative of a in ℚ[i][x]/(f) |
| `qradd` | `.11110000011.` | `qradd` | `ℚ[i][x] → ℚ[i][x] → ℚ[i][x] → ℚ[i][x]` | qradd(f, a, b) = a + b in ℚ[i][x]/(f) |
| `qrsub` | `.11110000100.` | `qrsub` | `ℚ[i][x] → ℚ[i][x] → ℚ[i][x] → ℚ[i][x]` | a − b in ℚ[i][x]/(f) |
| `qrneg` | `.11110000101.` | `qrneg` | `ℚ[i][x] → ℚ[i][x] → ℚ[i][x]` | −a in ℚ[i][x]/(f) |
| `qrmul` | `.11110000110.` | `qrmul` | `ℚ[i][x] → ℚ[i][x] → ℚ[i][x] → ℚ[i][x]` | a · b in ℚ[i][x]/(f) |
| `qrinv` | `.11110000111.` | `qrinv` | `ℚ[i][x] → ℚ[i][x] → ℚ[i][x]` | the inverse of a in ℚ[i][x]/(f), [] when a is not a unit (gcd(a, f) is not constant) or a = 0 |
| `qrisunit` | `.11110001000.` | `qrisunit` | `ℚ[i][x] → ℚ[i][x] → 𝔹` | is a a unit of ℚ[i][x]/(f)?  (gcd(a, f) = 1) |
| `qrpow` | `.11110001001.` | `qrpow` | `ℚ[i][x] → ℚ[i][x] → ℤ → ℚ[i][x]` | aⁿ in ℚ[i][x]/(f) by squaring (n < 0: the power of the inverse; [] if a is not a unit) |
| `qrdimension` | `.11110001010.` | `qrdimension` | `ℚ[i][x] → ℕ` | the dimension of ℚ[i][x]/(f) over ℚ[i]: deg f |
| `qrisfield` | `.11110001011.` | `qrisfield` | `(𝔏 ℚ) → 𝔹` | is ℚ[x]/(f) a field?  (f irreducible over ℚ) |
| `polycrt` | `.11110001100.` | `polycrt` | `(𝔏 ℚ[i][x]) → (𝔏 ℚ[i][x]) → ℚ[i][x]` | polycrt(rs, ms): p ≡ rₖ (mod mₖ) for all k, of degree < Σ deg mₖ ([] if the moduli are not pairwise coprime) |
| `mpoly` | `.11110011110.` | `mpoly` | `ℕ → ℚ[i][𝐱] → ℚ[i][𝐱]` | mpoly(o, p): the canonical form of a list of terms in the monomial order o (0 lex, 1 grlex, 2 grevlex): sorted decreasingly, like terms merged, zero terms dropped, exponent lists padded |
| `mpadd` | `.11110100110.` | `mpadd` | `ℕ → ℚ[i][𝐱] → ℚ[i][𝐱] → ℚ[i][𝐱]` | p + q in the monomial order o |
| `mpsub` | `.11110100111.` | `mpsub` | `ℕ → ℚ[i][𝐱] → ℚ[i][𝐱] → ℚ[i][𝐱]` | p − q |
| `mpneg` | `.11110101000.` | `mpneg` | `ℕ → ℚ[i][𝐱] → ℚ[i][𝐱]` | −p |
| `mpscale` | `.11110101001.` | `mpscale` | `ℕ → ℚ[i] → ℚ[i][𝐱] → ℚ[i][𝐱]` | c·p |
| `mpmul` | `.11110101010.` | `mpmul` | `ℕ → ℚ[i][𝐱] → ℚ[i][𝐱] → ℚ[i][𝐱]` | p · q |
| `mppow` | `.11110101011.` | `mppow` | `ℕ → ℚ[i][𝐱] → ℕ → ℚ[i][𝐱]` | pⁿ (p⁰ = 1) |
| `mpeval` | `.11110101100.` | `mpeval` | `ℚ[i][𝐱] → (𝔏 ℚ[i]) → ℚ[i]` | the value of p at a point (a list of values for the variables) |
| `mpdegree` | `.11110101101.` | `mpdegree` | `ℚ[i][𝐱] → ℤ` | the total degree of p (−1 for the zero polynomial) |
| `mpderiv` | `.11110101110.` | `mpderiv` | `ℕ → ℚ[i][𝐱] → ℕ → ℚ[i][𝐱]` | the partial derivative of p with respect to variable j (0-based) |
| `mpsubst` | `.11110101111.` | `mpsubst` | `ℕ → ℚ[i][𝐱] → ℕ → ℚ[i][𝐱] → ℚ[i][𝐱]` | mpsubst(o, p, j, q): p with the variable j replaced by the polynomial q |
| `mplc` | `.11110110000.` | `mplc` | `ℕ → ℚ[i][𝐱] → ℚ[i]` | the leading coefficient of p in the order o (0 for the zero polynomial) |
| `mplm` | `.11110110001.` | `mplm` | `ℕ → ℚ[i][𝐱] → (𝔏 ℕ)` | the exponent list of the leading monomial of p in the order o ([] for the zero polynomial) |
| `mpdivide` | `.11110110111.` | `mpdivide` | `ℕ → ℚ[i][𝐱] → (𝔏 ℚ[i][𝐱]) → (𝔓 (𝔏 ℚ[i][𝐱]) ℚ[i][𝐱])` | mpdivide(o, p, F): (quotients, remainder) with p = Σ qₖ·fₖ + r, no term of r divisible by a leading monomial of F, lm(qₖ fₖ) ≤ lm(p) (the division algorithm: the divisors in the order given; a zero divisor never divides) |
| `mpreduce` | `.11110111000.` | `mpreduce` | `ℕ → ℚ[i][𝐱] → (𝔏 ℚ[i][𝐱]) → ℚ[i][𝐱]` | the remainder of p on division by the list F |
| `spoly` | `.11110111010.` | `spoly` | `ℕ → ℚ[i][𝐱] → ℚ[i][𝐱] → ℚ[i][𝐱]` | the S-polynomial of two polynomials: (m/lt f)·f − (m/lt g)·g, m the lcm of the leading monomials ([] if either is zero) |
| `groebner` | `.11111000001.` | `groebner` | `ℕ → (𝔏 ℚ[i][𝐱]) → (𝔏 ℚ[i][𝐱])` | a Gröbner basis of the ideal generated by the polynomials, in the monomial order o (Buchberger's algorithm, product criterion; monic elements, in the order found; not minimal in general — use reducedgroebner for the canonical basis) |
| `reducedgroebner` | `.11111000110.` | `reducedgroebner` | `ℕ → (𝔏 ℚ[i][𝐱]) → (𝔏 ℚ[i][𝐱])` | the reduced Gröbner basis of the ideal in the monomial order o: monic, minimal, every term of every element reduced by the others, sorted by increasing leading monomial — unique for the ideal and the order ([] for the zero ideal, [1] for the unit ideal) |
| `idealmember` | `.11111000111.` | `idealmember` | `ℕ → ℚ[i][𝐱] → (𝔏 ℚ[i][𝐱]) → 𝔹` | does p lie in the ideal generated by the polynomials (its remainder on a Gröbner basis is zero)? |
| `idealequal` | `.11111001000.` | `idealequal` | `ℕ → (𝔏 ℚ[i][𝐱]) → (𝔏 ℚ[i][𝐱]) → 𝔹` | do two lists of polynomials generate the same ideal? (equal reduced Gröbner bases) |
| `isgroebner` | `.11111001001.` | `isgroebner` | `ℕ → (𝔏 ℚ[i][𝐱]) → 𝔹` | is the list a Gröbner basis of the ideal it generates? (every S-polynomial reduces to zero) |
| `eliminate` | `.11111001010.` | `eliminate` | `ℕ → (𝔏 ℚ[i][𝐱]) → (𝔏 ℚ[i][𝐱])` | eliminate(k, F): a basis of the polynomials of the ideal generated by F that do not involve the first k variables (the elements free of x₀ … xₖ₋₁ of the reduced lexicographic Gröbner basis) |
| `mpstr` | `.11111010000.` | `mpstr` | `ℕ → ℚ[i][𝐱] → 𝕊` | the polynomial in human notation in the order o, leading term first: "x^2*y - 3*z + 1/2", "0" |

### Fields: finite fields GF(p) and GF(pⁿ), number fields ℚ(α), algebraic numbers (`lib/field.imo`)

| spec | bin | human | class | meaning |
|:--:|:--|:--|:--|:--|
| `lp_fd` | `.1000111110011.` |  | `(𝔏 ℚ) → 𝕊` | a list of coefficients, as it is printed |
| `fpoly` | `.11111100011.` | `fpoly` | `ℕ → (𝔏 ℤ) → (𝔏 ℕ)` | fpoly(p, f): the coefficients reduced modulo p, trailing zeros removed — the canonical form over GF(p) |
| `fpadd` | `.11111100100.` | `fpadd` | `ℕ → (𝔏 ℤ) → (𝔏 ℤ) → (𝔏 ℕ)` | f + g over GF(p) |
| `fpneg` | `.11111100101.` | `fpneg` | `ℕ → (𝔏 ℤ) → (𝔏 ℕ)` | −f over GF(p) |
| `fpsub` | `.11111100110.` | `fpsub` | `ℕ → (𝔏 ℤ) → (𝔏 ℤ) → (𝔏 ℕ)` | f − g over GF(p) |
| `fpscale` | `.11111100111.` | `fpscale` | `ℕ → ℤ → (𝔏 ℤ) → (𝔏 ℕ)` | c·f over GF(p) |
| `fpmul` | `.11111101000.` | `fpmul` | `ℕ → (𝔏 ℤ) → (𝔏 ℤ) → (𝔏 ℕ)` | f · g over GF(p) |
| `fpdegree` | `.11111100000.` | `fpdegree` | `(𝔏 ℕ) → ℤ` | the degree of a polynomial in canonical form (−1 for the zero polynomial) |
| `fpmonic` | `.11111101001.` | `fpmonic` | `ℕ → (𝔏 ℤ) → (𝔏 ℕ)` | the monic multiple of f over GF(p) (the zero polynomial stays) |
| `fpdivmod` | `.11111101010.` | `fpdivmod` | `ℕ → (𝔏 ℤ) → (𝔏 ℤ) → (𝔓 (𝔏 ℕ) (𝔏 ℕ))` | fpdivmod(p, f, g): (quotient, remainder) with f = q·g + r, deg r < deg g; (0, f) for g = 0 |
| `fpquo` | `.11111101011.` | `fpquo` | `ℕ → (𝔏 ℤ) → (𝔏 ℤ) → (𝔏 ℕ)` | the quotient of f by g over GF(p) |
| `fprem` | `.11111101100.` | `fprem` | `ℕ → (𝔏 ℤ) → (𝔏 ℤ) → (𝔏 ℕ)` | the remainder of f modulo g over GF(p) |
| `fpgcd` | `.11111101110.` | `fpgcd` | `ℕ → (𝔏 ℤ) → (𝔏 ℤ) → (𝔏 ℕ)` | the monic gcd over GF(p) (gcd(0, 0) = 0) |
| `fpegcd` | `.11111110111.` | `fpegcd` | `ℕ → (𝔏 ℤ) → (𝔏 ℤ) → (𝔓 (𝔏 ℕ) (𝔓 (𝔏 ℕ) (𝔏 ℕ)))` | fpegcd(p, f, g): (d, (s, t)) with s·f + t·g = d = gcd(f, g) monic |
| `fppowmod` | `.11111111001.` | `fppowmod` | `ℕ → (𝔏 ℤ) → ℕ → (𝔏 ℤ) → (𝔏 ℕ)` | fppowmod(p, f, n, m): fⁿ mod m over GF(p) by squaring (m = 0: fⁿ itself is not computed — the result is []) |
| `fpderiv` | `.11111111010.` | `fpderiv` | `ℕ → (𝔏 ℤ) → (𝔏 ℕ)` | the derivative f′ over GF(p) |
| `fpeval` | `.11111111011.` | `fpeval` | `ℕ → (𝔏 ℤ) → ℤ → ℕ` | f(a) over GF(p) |
| `fproots` | `.11111111100.` | `fproots` | `ℕ → (𝔏 ℤ) → (𝔏 ℕ)` | the roots of f in GF(p), ascending (every element for f = 0) |
| `fpirreducible` | `.11111111111.` | `fpirreducible` | `ℕ → (𝔏 ℤ) → 𝔹` | is f irreducible over GF(p)? (degree ≥ 1; Ben-Or's test) |
| `fpfactor` | `.100000010011.` | `fpfactor` | `ℕ → (𝔏 ℤ) → (𝔓 ℕ (𝔏 (𝔓 (𝔏 ℕ) ℕ)))` | fpfactor(p, f): the complete factorisation over GF(p): (c, [(g, k)]) with f = c·Π gᵏ, c the leading coefficient, every g monic and irreducible, sorted by degree then coefficients; (0, []) for f = 0, (c, []) for a constant |
| `numirreducible` | `.100000010100.` | `numirreducible` | `ℕ → ℕ → ℕ` | the number of monic irreducible polynomials of degree n over GF(p): (1/n)·Σ_(d | n) μ(d) p^(n/d) |
| `irreduciblepoly` | `.100000010111.` | `irreduciblepoly` | `ℕ → ℕ → (𝔏 ℕ)` | irreduciblepoly(p, n): the first monic irreducible polynomial of degree n ≥ 1 over GF(p), the candidates xⁿ + Σ aⱼxʲ taken in the order of Σ aⱼpʲ (x² + x + 1 over GF(2), x³ + x + 1, x⁴ + x + 1, …) |
| `isprimitivepoly` | `.100000011001.` | `isprimitivepoly` | `ℕ → (𝔏 ℤ) → 𝔹` | is f a primitive polynomial over GF(p) — monic, irreducible, and x generates the multiplicative group of GF(p)[x]/(f)? |
| `primitivepoly` | `.100000011010.` | `primitivepoly` | `ℕ → ℕ → (𝔏 ℕ)` | primitivepoly(p, n): the first monic primitive polynomial of degree n ≥ 1 over GF(p), in the order of irreduciblepoly (x² + x + 1 and x³ + x + 1 over GF(2); for n = 1 the first x + a whose root −a is a primitive root modulo p) |
| `gf` | `.10101010000.` | `gf` | `ℕ → ℕ → (𝔓 ℕ (𝔏 ℕ))` | gf(p, n): the field GF(pⁿ) as the pair (p, m), m = primitivepoly(p, n) (so that x is a generator of the multiplicative group); another irreducible modulus m can be used as the pair (p, m) |
| `gfchar` | `.100000011011.` | `gfchar` | `(𝔓 ℕ (𝔏 ℕ)) → ℕ` | the characteristic p of the field |
| `gfmodulus` | `.100000011100.` | `gfmodulus` | `(𝔓 ℕ (𝔏 ℕ)) → (𝔏 ℕ)` | the defining polynomial m of the field |
| `gfdegree` | `.100000011101.` | `gfdegree` | `(𝔓 ℕ (𝔏 ℕ)) → ℕ` | the degree n of the field over GF(p) |
| `gfsize` | `.100000011110.` | `gfsize` | `(𝔓 ℕ (𝔏 ℕ)) → ℕ` | the number of elements pⁿ |
| `gfelement` | `.100000011111.` | `gfelement` | `(𝔓 ℕ (𝔏 ℕ)) → (𝔏 ℤ) → (𝔏 ℕ)` | the element of the field represented by a polynomial over GF(p) (reduced modulo p and m) |
| `gfadd` | `.100000100000.` | `gfadd` | `(𝔓 ℕ (𝔏 ℕ)) → (𝔏 ℤ) → (𝔏 ℤ) → (𝔏 ℕ)` | a + b in GF(pⁿ) |
| `gfsub` | `.100000100001.` | `gfsub` | `(𝔓 ℕ (𝔏 ℕ)) → (𝔏 ℤ) → (𝔏 ℤ) → (𝔏 ℕ)` | a − b in GF(pⁿ) |
| `gfneg` | `.100000100010.` | `gfneg` | `(𝔓 ℕ (𝔏 ℕ)) → (𝔏 ℤ) → (𝔏 ℕ)` | −a in GF(pⁿ) |
| `gfmul` | `.100000100011.` | `gfmul` | `(𝔓 ℕ (𝔏 ℕ)) → (𝔏 ℤ) → (𝔏 ℤ) → (𝔏 ℕ)` | a · b in GF(pⁿ) |
| `gfinv` | `.100000100100.` | `gfinv` | `(𝔓 ℕ (𝔏 ℕ)) → (𝔏 ℤ) → (𝔏 ℕ)` | the inverse of a in GF(pⁿ) (extended Euclid with the modulus); [] for a = 0 |
| `gfdiv` | `.100000100101.` | `gfdiv` | `(𝔓 ℕ (𝔏 ℕ)) → (𝔏 ℤ) → (𝔏 ℤ) → (𝔏 ℕ)` | a / b in GF(pⁿ) ([] for b = 0) |
| `gfpow` | `.100000100110.` | `gfpow` | `(𝔓 ℕ (𝔏 ℕ)) → (𝔏 ℤ) → ℤ → (𝔏 ℕ)` | aᵉ in GF(pⁿ) by squaring (e < 0: a power of the inverse; 0⁰ = 1) |
| `gfelements` | `.100000100111.` | `gfelements` | `(𝔓 ℕ (𝔏 ℕ)) → (𝔏 (𝔏 ℕ))` | all pⁿ elements, in the order of Σ aⱼpʲ (0 = [] first) |
| `gforder` | `.100000101001.` | `gforder` | `(𝔓 ℕ (𝔏 ℕ)) → (𝔏 ℤ) → ℕ` | the multiplicative order of a in GF(pⁿ) (0 for a = 0) |
| `gfisprimitive` | `.100000101010.` | `gfisprimitive` | `(𝔓 ℕ (𝔏 ℕ)) → (𝔏 ℤ) → 𝔹` | does a generate the multiplicative group of GF(pⁿ)? |
| `gfprimitive` | `.100000101011.` | `gfprimitive` | `(𝔓 ℕ (𝔏 ℕ)) → (𝔏 ℕ)` | the first primitive element of GF(pⁿ) in the order of gfelements |
| `gflog` | `.100000101110.` | `gflog` | `(𝔓 ℕ (𝔏 ℕ)) → (𝔏 ℤ) → (𝔏 ℤ) → ℤ` | gflog(F, g, a): the least k ≥ 0 with gᵏ = a (the discrete logarithm by repeated multiplication), −1 if there is none |
| `gffrob` | `.100000101111.` | `gffrob` | `(𝔓 ℕ (𝔏 ℕ)) → (𝔏 ℤ) → (𝔏 ℕ)` | the Frobenius map a ↦ aᵖ |
| `gftrace` | `.100000110001.` | `gftrace` | `(𝔓 ℕ (𝔏 ℕ)) → (𝔏 ℤ) → ℕ` | Tr(a) = a + aᵖ + … + aᵖ^(n−1), an element of GF(p) |
| `gfnorm` | `.100000110010.` | `gfnorm` | `(𝔓 ℕ (𝔏 ℕ)) → (𝔏 ℤ) → ℕ` | N(a) = a·aᵖ·…·aᵖ^(n−1) = a^((pⁿ − 1)/(p − 1)), an element of GF(p) |
| `gfconjugates` | `.100000110011.` | `gfconjugates` | `(𝔓 ℕ (𝔏 ℕ)) → (𝔏 ℤ) → (𝔏 (𝔏 ℕ))` | the distinct conjugates of a over GF(p): a, aᵖ, … until a repeats |
| `gfminpoly` | `.100000110101.` | `gfminpoly` | `(𝔓 ℕ (𝔏 ℕ)) → (𝔏 ℤ) → (𝔏 ℕ)` | the minimal polynomial of a over GF(p) — monic, irreducible, of degree dividing n: Π (y − c) over the conjugates c of a |
| `gfsqrt` | `.100000110110.` | `gfsqrt` | `(𝔓 ℕ (𝔏 ℕ)) → (𝔏 ℤ) → (𝔏 (𝔏 ℕ))` | all square roots of a in GF(pⁿ): [] if a is a non-square, [0] for 0, two roots (±r) otherwise, one in characteristic 2 |
| `gfissquare` | `.100000110111.` | `gfissquare` | `(𝔓 ℕ (𝔏 ℕ)) → (𝔏 ℤ) → 𝔹` | is a a square in GF(pⁿ)? (Euler's criterion a^((q−1)/2) = 1 for odd characteristic; every element in characteristic 2) |
| `gfroots` | `.100000111000.` | `gfroots` | `(𝔓 ℕ (𝔏 ℕ)) → (𝔏 (𝔏 ℤ)) → (𝔏 (𝔏 ℕ))` | the roots in GF(pⁿ) of a polynomial whose coefficients are elements of the field (lowest degree first), in the order of gfelements |
| `gfsubfields` | `.100000111001.` | `gfsubfields` | `ℕ → (𝔏 ℕ)` | the degrees of the subfields of GF(pⁿ) over GF(p): the divisors of n (one subfield of each such degree) |
| `nfmatrix` | `.100000111010.` | `nfmatrix` | `(𝔏 ℚ) → (𝔏 ℚ) → (𝔏 (𝔏 ℚ))` | nfmatrix(f, a): the matrix of the multiplication by a in ℚ[x]/(f) in the basis 1, x, …, xⁿ⁻¹ (column j: the coordinates of a·xʲ) |
| `nfcharpoly` | `.100000111011.` | `nfcharpoly` | `(𝔏 ℚ) → (𝔏 ℚ) → (𝔏 ℚ)` | the characteristic polynomial of a over ℚ (degree n; a power of the minimal polynomial) |
| `nfminpoly` | `.100000111100.` | `nfminpoly` | `(𝔏 ℚ) → (𝔏 ℚ) → (𝔏 ℚ)` | the minimal polynomial of a over ℚ (monic; of degree dividing n) |
| `nfdegree` | `.100000111101.` | `nfdegree` | `(𝔏 ℚ) → (𝔏 ℚ) → ℕ` | the degree [ℚ(a) : ℚ] of the element a (the degree of its minimal polynomial) |
| `nftrace` | `.100000111110.` | `nftrace` | `(𝔏 ℚ) → (𝔏 ℚ) → ℚ` | the trace Tr(a) of a ∈ ℚ(α) over ℚ (the trace of the multiplication matrix: the sum of the conjugates of a) |
| `nfnorm` | `.100000111111.` | `nfnorm` | `(𝔏 ℚ) → (𝔏 ℚ) → ℚ` | the norm N(a) of a ∈ ℚ(α) over ℚ (the determinant of the multiplication matrix: the product of the conjugates of a) |
| `nfisintegral` | `.100001000000.` | `nfisintegral` | `(𝔏 ℚ) → (𝔏 ℚ) → 𝔹` | is a an algebraic integer? (its minimal polynomial has integer coefficients) |
| `nfdiscriminant` | `.100001000001.` | `nfdiscriminant` | `(𝔏 ℚ) → ℚ` | the discriminant of the polynomial f — the discriminant of the basis 1, α, …, αⁿ⁻¹ of ℚ(α) (the field discriminant divides it) |
| `algsum` | `.100001000110.` | `algsum` | `(𝔏 ℚ) → (𝔏 ℚ) → (𝔏 (𝔏 ℚ))` | algsum(f, g): the irreducible factors of the polynomial with the roots α + β (α a root of f, β of g); f, g non-constant |
| `algneg` | `.100001000111.` | `algneg` | `(𝔏 ℚ) → (𝔏 (𝔏 ℚ))` | algneg(f): the irreducible factors of the polynomial with the roots −α |
| `algdiff` | `.100001001000.` | `algdiff` | `(𝔏 ℚ) → (𝔏 ℚ) → (𝔏 (𝔏 ℚ))` | algdiff(f, g): the polynomial with the roots α − β |
| `algprod` | `.100001001001.` | `algprod` | `(𝔏 ℚ) → (𝔏 ℚ) → (𝔏 (𝔏 ℚ))` | algprod(f, g): the irreducible factors of the polynomial with the roots α·β; [x] when f or g has the root 0 (f(0) = 0 or g(0) = 0: take f, g without the factor x) |
| `alginv` | `.100001001010.` | `alginv` | `(𝔏 ℚ) → (𝔏 (𝔏 ℚ))` | alginv(f): the irreducible factors of the polynomial with the roots 1/α (the reversed polynomial; the root 0 is dropped) |
| `algquot` | `.100001001011.` | `algquot` | `(𝔏 ℚ) → (𝔏 ℚ) → (𝔏 (𝔏 ℚ))` | algquot(f, g): the polynomial with the roots α/β |
| `algpow` | `.100001001100.` | `algpow` | `(𝔏 ℚ) → ℕ → (𝔏 (𝔏 ℚ))` | algpow(f, k): the polynomial with the roots αᵏ (k ≥ 1) |
| `algroot` | `.100001001101.` | `algroot` | `(𝔏 ℚ) → ℕ → (𝔏 (𝔏 ℚ))` | algroot(f, k): the irreducible factors of f(xᵏ), the polynomials with the roots α^(1/k) (k ≥ 1) |

### Groups: permutations, finite groups as sorted lists, subgroups, cosets, conjugacy, actions (`lib/group.imo`)

| spec | bin | human | class | meaning |
|:--:|:--|:--|:--|:--|
| `pid` | `.10000101000.` | `pid` | `ℕ → (𝔏 ℕ)` | the identity permutation of n points [0, 1, …, n − 1] |
| `isperm` | `.10000101001.` | `isperm` | `(𝔏 ℕ) → 𝔹` | is the list a permutation of {0, …, n − 1} (n its length)? |
| `pm_gr` | `.1000111101011.` |  | `(𝔏 ℕ) → α → α` | the bound of the functions on permutations: the argument is one |
| `pl_gr` | `.1000111101101.` |  | `(𝔏 (𝔏 ℕ)) → α → α` | … every element of the list is one |
| `gp_gr` | `.1000111101110.` |  | `(𝔏 (𝔏 ℕ)) → (𝔏 (𝔏 (𝔏 𝔹))) → α → α` | the bound of the functions on groups: ξ (read as σ) is one |
| `sb_gr` | `.1000111101111.` |  | `(𝔏 (𝔏 ℕ)) → (𝔏 (𝔏 ℕ)) → (𝔓 (𝔏 (𝔏 (𝔏 𝔹))) (𝔏 (𝔏 (𝔏 𝔹)))) → α → α` | … η is a subgroup of the group ξ |
| `pcompose` | `.10000101010.` | `pcompose` | `(𝔏 ℕ) → (𝔏 ℕ) → (𝔏 ℕ)` | composition (p ∘ q)(i) = p(q(i)); the shorter permutation is extended by fixed points |
| `pinverse` | `.10000101011.` | `pinverse` | `(𝔏 ℕ) → (𝔏 ℕ)` | the inverse permutation p⁻¹ |
| `papply` | `.10000101100.` | `papply` | `(𝔏 ℕ) → ℕ → ℕ` | the image p(i) of a point (a point beyond the list is fixed) |
| `porder` | `.10000101101.` | `porder` | `(𝔏 ℕ) → ℕ` | the order of a permutation: the lcm of its cycle lengths |
| `ppow` | `.10000101110.` | `ppow` | `(𝔏 ℕ) → ℤ → (𝔏 ℕ)` | the power pᵏ, k ∈ ℤ (k is reduced modulo the order, then square and multiply) |
| `pcycles` | `.10000101111.` | `pcycles` | `(𝔏 ℕ) → (𝔏 (𝔏 ℕ))` | the cycles of length ≥ 2, each starting at its least point, sorted by that point |
| `fromcycles` | `.10000110010.` | `fromcycles` | `ℕ → (𝔏 (𝔏 ℕ)) → (𝔏 ℕ)` | the permutation of max(n, 1 + largest point) points with the given cycles; cycles that overlap are composed, the first one last applied: c₁ ∘ c₂ ∘ … |
| `psign` | `.10000110011.` | `psign` | `(𝔏 ℕ) → ℤ` | the sign of a permutation: 1 (even) or −1 (odd) |
| `iseven` | `.10000110100.` | `iseven` | `(𝔏 ℕ) → 𝔹` | is the permutation even (a product of an even number of transpositions)? |
| `cycletype` | `.10000110101.` | `cycletype` | `(𝔏 ℕ) → (𝔏 ℕ)` | the cycle type: the lengths of all cycles, fixed points included, in decreasing order (a partition of n) |
| `pconj` | `.10000110110.` | `pconj` | `(𝔏 ℕ) → (𝔏 ℕ) → (𝔏 ℕ)` | the conjugate q p q⁻¹ of p by q |
| `generate` | `.10000110111.` | `generate` | `(𝔏 (𝔏 ℕ)) → (𝔏 (𝔏 ℕ))` | the group generated by a list of permutations: all its elements, sorted lexicographically (closure by search) |
| `symgroup` | `.10000111001.` | `symgroup` | `ℕ → (𝔏 (𝔏 ℕ))` | the symmetric group Sₙ: all n! permutations of n points, sorted (S₀ = [[]]) |
| `altgroup` | `.10000111010.` | `altgroup` | `ℕ → (𝔏 (𝔏 ℕ))` | the alternating group Aₙ: the even permutations of n points, sorted |
| `cyclicgroup` | `.10001000001.` | `cyclicgroup` | `ℕ → (𝔏 (𝔏 ℕ))` | the cyclic group Cₙ: the n rotations of n points, sorted (C₀ is the trivial group [[]]) |
| `kleingroup` | `.10001000010.` | `kleingroup` | `(𝔏 (𝔏 ℕ))` | the Klein four-group V₄ = {id, (0 1)(2 3), (0 2)(1 3), (0 3)(1 2)} on 4 points |
| `dihedralgroup` | `.10001000011.` | `dihedralgroup` | `ℕ → (𝔏 (𝔏 ℕ))` | the dihedral group of order 2n: the symmetries of the n-gon on its n vertices (n ≥ 3); D₁ = C₂ on 2 points, D₂ = V₄ on 4 points, D₀ = [[]] |
| `regular` | `.10001001100.` | `regular` | `(𝔏 ℕ) → (ℕ → ℕ → ℕ) → (𝔏 (𝔏 ℕ))`<br>`(𝔏 ℤ) → (ℤ → ℤ → ℤ) → (𝔏 (𝔏 ℕ))`<br>`(𝔏 ℚ) → (ℚ → ℚ → ℚ) → (𝔏 (𝔏 ℕ))`<br>`(𝔏 ℤ[i]) → (ℤ[i] → ℤ[i] → ℤ[i]) → (𝔏 (𝔏 ℕ))`<br>`(𝔏 ℚ[i]) → (ℚ[i] → ℚ[i] → ℚ[i]) → (𝔏 (𝔏 ℕ))` | Cayley's theorem: the group of the left multiplications x ↦ g·x, as permutations of the positions of the (distinct) elements; an error unless the elements form a group under the operation (closed, every x ↦ g·x a bijection, g ↦ (x ↦ g·x) injective, associative; O(n⁴) checks, small n) |
| `regular𝔻` | `.10001001101.` | `regular` | `(𝔏 𝔻) → (𝔻 → 𝔻 → 𝔻) → (𝔏 (𝔏 ℕ))` | Cayley's theorem for elements of the Cayley–Dickson tower (e.g. the quaternion units under ⊠𝔻) |
| `regularᵖ` | `.10001001110.` | `regular` | `(𝔏 (𝔏 ℕ)) → ((𝔏 ℕ) → (𝔏 ℕ) → (𝔏 ℕ)) → (𝔏 (𝔏 ℕ))` | Cayley's theorem for elements that are lists (e.g. permutations under pcompose; compared entry by entry) |
| `regularᵐ` | `.10001001111.` | `regular` | `(𝔏 (𝔏 (𝔏 ℚ[i]))) → ((𝔏 (𝔏 ℚ[i])) → (𝔏 (𝔏 ℚ[i])) → (𝔏 (𝔏 ℚ[i]))) → (𝔏 (𝔏 ℕ))` | Cayley's theorem for matrices (e.g. under mmul) |
| `quaterniongroup` | `.10001010000.` | `quaterniongroup` | `(𝔏 (𝔏 ℕ))` | the quaternion group Q₈ = {±1, ±i, ±j, ±k} of the Cayley–Dickson tower, by Cayley's theorem on 8 points (1, −1, i, −i, j, −j, k, −k) |
| `grouporder` | `.10010001111.` | `grouporder` | `(𝔏 (𝔏 ℕ)) → ℕ` | the order |G|: the number of distinct elements of the list |
| `isgroup` | `.10010010000.` | `isgroup` | `(𝔏 (𝔏 ℕ)) → 𝔹` | is the list a group: non-empty, permutations (padded to one degree), closed under composition? |
| `issubgroup` | `.10010010001.` | `issubgroup` | `(𝔏 (𝔏 ℕ)) → (𝔏 (𝔏 ℕ)) → 𝔹` | is H a subgroup of G (G a group, H ⊆ G non-empty and closed)? |
| `isnormal` | `.10010010010.` | `isnormal` | `(𝔏 (𝔏 ℕ)) → (𝔏 (𝔏 ℕ)) → 𝔹` | is H a normal subgroup of the group G (g H g⁻¹ = H for every g ∈ G)? |
| `leftcosets` | `.10010010011.` | `leftcosets` | `(𝔏 (𝔏 ℕ)) → (𝔏 (𝔏 ℕ)) → (𝔏 (𝔏 (𝔏 ℕ)))` | the left cosets gH of the subgroup H in G, each sorted, in order of their least element; an error unless H is a subgroup of the group G |
| `rightcosets` | `.10010010100.` | `rightcosets` | `(𝔏 (𝔏 ℕ)) → (𝔏 (𝔏 ℕ)) → (𝔏 (𝔏 (𝔏 ℕ)))` | the right cosets Hg of the subgroup H in G, each sorted, in order of their least element; an error unless H is a subgroup of the group G |
| `index` | `.10010010101.` | `index` | `(𝔏 (𝔏 ℕ)) → (𝔏 (𝔏 ℕ)) → ℕ` | the index [G : H] = |G| / |H| of the subgroup H; an error unless H is a subgroup of the group G |
| `conjclasses` | `.10010010110.` | `conjclasses` | `(𝔏 (𝔏 ℕ)) → (𝔏 (𝔏 (𝔏 ℕ)))` | the conjugacy classes {x g x⁻¹} of the group G, each sorted, in order of their least element; an error unless G is a group |
| `center` | `.10010010111.` | `center` | `(𝔏 (𝔏 ℕ)) → (𝔏 (𝔏 ℕ))` | the centre Z(G): the elements that commute with every element (sorted) |
| `centralizer` | `.10010011000.` | `centralizer` | `(𝔏 ℕ) → (𝔏 (𝔏 ℕ)) → (𝔏 (𝔏 ℕ))` | the centralizer C_G(x): the elements of G that commute with x (sorted; x and G padded to one degree) |
| `normalizer` | `.10010011001.` | `normalizer` | `(𝔏 (𝔏 ℕ)) → (𝔏 (𝔏 ℕ)) → (𝔏 (𝔏 ℕ))` | the normalizer N_G(H): the elements g of G with g H g⁻¹ = H (H any set of permutations; sorted) |
| `commutatorsubgroup` | `.10010011010.` | `commutatorsubgroup` | `(𝔏 (𝔏 ℕ)) → (𝔏 (𝔏 ℕ))` | the derived subgroup G′ = [G, G], generated by the commutators a b a⁻¹ b⁻¹ (sorted); an error unless G is a group |
| `issolvable` | `.10010011011.` | `issolvable` | `(𝔏 (𝔏 ℕ)) → 𝔹` | is the group solvable (its derived series G ⊇ G′ ⊇ G″ ⊇ … reaches the trivial group)? ⊥ unless G is a group |
| `isabelian` | `.10010011100.` | `isabelian` | `(𝔏 (𝔏 ℕ)) → 𝔹` | is G an abelian group (a b = b a for all elements)? ⊥ unless G is a group |
| `iscyclic` | `.10010011101.` | `iscyclic` | `(𝔏 (𝔏 ℕ)) → 𝔹` | is G a cyclic group (it has an element of order |G|)? ⊥ unless G is a group |
| `elementorders` | `.10010011110.` | `elementorders` | `(𝔏 (𝔏 ℕ)) → (𝔏 (𝔓 ℕ ℕ))` | the element-order statistics: the pairs (order, number of elements of that order), by increasing order; an error unless G is a group |
| `exponent` | `.10010011111.` | `exponent` | `(𝔏 (𝔏 ℕ)) → ℕ` | the exponent of G: the lcm of the orders of its elements; an error unless G is a group |
| `orbit` | `.10010100000.` | `orbit` | `(𝔏 (𝔏 ℕ)) → ℕ → (𝔏 ℕ)` | the orbit of the point i under the group generated by the list (a group or generators), sorted; [i] for a point beyond the degree |
| `orbits` | `.10010100001.` | `orbits` | `(𝔏 (𝔏 ℕ)) → (𝔏 (𝔏 ℕ))` | the orbits on 0 … n − 1 (n the degree) of the group generated by the list, each sorted, in order of their least point |
| `stabilizer` | `.10010100010.` | `stabilizer` | `(𝔏 (𝔏 ℕ)) → ℕ → (𝔏 (𝔏 ℕ))` | the stabilizer of the point i: the elements g with g(i) = i (sorted; all of G for a point beyond the degree) |
| `burnside` | `.10010100011.` | `burnside` | `(𝔏 (𝔏 ℕ)) → ℕ` | the number of orbits of the group on its points 0 … n − 1, by Burnside's lemma (the mean number of fixed points); an error unless G is a group |
| `cayleytable` | `.10010100100.` | `cayleytable` | `(𝔏 (𝔏 ℕ)) → (𝔏 (𝔏 ℕ))` | the Cayley table: entry (i, j) is the position k of gᵢ∘gⱼ = g_k in the sorted element list; an error unless G is a group |
| `directproduct` | `.10010100101.` | `directproduct` | `(𝔏 (𝔏 ℕ)) → (𝔏 (𝔏 ℕ)) → (𝔏 (𝔏 ℕ))` | the direct product G × H acting on disjoint points: (g, h) acts as g on 0 … n − 1 and as h on n, n + 1, … (sorted) |
| `sylow` | `.10010100110.` | `sylow` | `(𝔏 (𝔏 ℕ)) → ℕ → (𝔏 (𝔏 ℕ))` | a Sylow p-subgroup of G (order the largest power of p dividing |G|; sorted), grown inside normalizers; the trivial subgroup when p is not a prime or does not divide |G|; an error unless G is a group |
| `subgroups` | `.10010100111.` | `subgroups` | `(𝔏 (𝔏 ℕ)) → (𝔏 (𝔏 (𝔏 ℕ)))` | all subgroups of G, by increasing order then lexicographically (cyclic subgroups joined until closure; small groups: S₄ ~3 s, order 48 ~1 min); an error unless G is a group |
| `sameinvariants` | `.10010101001.` | `sameinvariants` | `(𝔏 (𝔏 ℕ)) → (𝔏 (𝔏 ℕ)) → 𝔹` | do the groups agree in order, element-order statistics, centre size, and being abelian, cyclic, solvable? A necessary condition for isomorphism, NOT a proof of it (⊥ unless both are groups) |
| `isomorphic` | `.10010101010.` | `isomorphic` | `(𝔏 (𝔏 ℕ)) → (𝔏 (𝔏 ℕ)) → 𝔹` | are the groups isomorphic? A real test: images of a generating list of G (same orders) are searched for a map that respects every edge of the Cayley graph and is injective; exponential in the number of generators (small groups, order ≲ 32) |
| `abelianinvariants` | `.10010101011.` | `abelianinvariants` | `(𝔏 (𝔏 ℕ)) → (𝔏 ℕ)` | the invariant factors d₁ | d₂ | … (all > 1) of the abelianization G/G′ ≅ ℤ/d₁ × ℤ/d₂ × … (of G itself when G is abelian), by a Smith normal form of the Cayley-graph relations; [] for a perfect group or a list that is not a group |
| `colorings` | `.10010101100.` | `colorings` | `(𝔏 (𝔏 ℕ)) → ℕ → ℕ` | the number of colourings of the n points with k colours up to the group (orbits on the kⁿ colourings, by Burnside: the mean of k^(number of cycles)); an error unless G is a group |
| `necklaces` | `.10010101101.` | `necklaces` | `ℕ → ℕ → ℕ` | the number of necklaces of n beads in k colours (colourings up to rotation) |
| `bracelets` | `.10010101110.` | `bracelets` | `ℕ → ℕ → ℕ` | the number of bracelets of n beads in k colours (colourings up to rotation and reflection) |
| `semidirect` | `.10010101111.` | `semidirect` | `ℕ → ℕ → ℕ → (𝔏 (𝔏 ℕ))` | the semidirect product ℤ/m ⋊ ℤ/n, the generator of ℤ/n acting by x ↦ a x, as its regular permutation group on m n points ((b, j) is the point b + m j, (b, j)(b′, j′) = (b + aʲ b′, j + j′)); for m, n ≥ 1, gcd(a, m) = 1 and aⁿ ≡ 1 (mod m) |

### Galois theory: Galois groups of polynomials over ℚ, cyclotomy, Frobenius (`lib/galois.imo`)

| spec | bin | human | class | meaning |
|:--:|:--|:--|:--|:--|
| `unitgroup` | `.100001001110.` | `unitgroup` | `ℕ → (𝔏 (𝔏 ℕ))` | the group (ℤ/n)× of the units of ℤ/n under multiplication, as a permutation group (Cayley's regular representation of the units of zunits(n)); it is also the Galois group of ℚ(ζₙ) over ℚ |
| `galoiscyclotomic` | `.100001001111.` | `galoiscyclotomic` | `ℕ → (𝔏 (𝔏 ℕ))` | the Galois group Gal(ℚ(ζₙ)/ℚ) ≅ (ℤ/n)×, of order φ(n): σₐ(ζ) = ζᵃ for a coprime to n, acting regularly on the primitive n-th roots of unity (the points of the group are the units of ℤ/n in increasing order) |
| `cyclotomicfactors` | `.100001010000.` | `cyclotomicfactors` | `ℕ → ℕ → (𝔏 (𝔏 ℕ))` | cyclotomicfactors(p, n): the irreducible factors of the cyclotomic polynomial Φₙ over GF(p) (p ∤ n): φ(n)/ord_n(p) factors, all of degree ord_n(p) — the order of the Frobenius of p in Gal(ℚ(ζₙ)/ℚ); sorted |
| `gfgalois` | `.100001010001.` | `gfgalois` | `(𝔓 ℕ (𝔏 ℕ)) → (𝔏 (𝔏 ℕ))` | the Galois group Gal(GF(pⁿ)/GF(p)) as a permutation group of the elements of gfelements(F) (the points are positions in that list): the cyclic group of order n generated by the Frobenius a ↦ aᵖ |
| `isgoodprime` | `.100001010010.` | `isgoodprime` | `(𝔏 ℤ) → ℕ → 𝔹` | isgoodprime(f, p): p is a prime that divides neither the leading coefficient nor the discriminant of f (f ∈ ℤ[x] of degree ≥ 1): the factorisation mod p is then square-free and describes the Frobenius element |
| `frobeniuspattern` | `.100001010011.` | `frobeniuspattern` | `(𝔏 ℤ) → ℕ → (𝔏 ℕ)` | frobeniuspattern(f, p): the degrees of the irreducible factors of f modulo p, with multiplicity, ascending — the cycle type of the Frobenius at p when p is a good prime |
| `frobeniuscensus` | `.100001010110.` | `frobeniuscensus` | `(𝔏 ℤ) → ℕ → (𝔏 (𝔏 ℕ))` | frobeniuscensus(f, B): the distinct cycle types met by the Frobenius elements at the good primes p ≤ B, sorted. Every pattern listed is the cycle type of an element of the Galois group; by Chebotarev's density theorem every type of the group occurs for a positive proportion of primes (a lower bound for the group, and an upper bound on the elements: the pattern of a good prime is never outside the group) |
| `eisensteinprime` | `.100001010111.` | `eisensteinprime` | `(𝔏 ℤ) → ℕ` | a prime p for which Eisenstein's criterion applies to the integer polynomial f (p divides every coefficient but the leading one, p ∤ the leading coefficient, p² ∤ the constant term), so that f is irreducible over ℚ; 0 if there is none (the polynomial may still be irreducible) |
| `iseisenstein` | `.100001011000.` | `iseisenstein` | `(𝔏 ℤ) → 𝔹` | does Eisenstein's criterion apply for some prime? |
| `isdiscsquare` | `.100001011001.` | `isdiscsquare` | `(𝔏 ℚ) → 𝔹` | is the discriminant of f a square of a rational number? (then the Galois group of f is contained in the alternating group Aₙ; false when the discriminant is 0 or negative) |
| `resolventcubic` | `.100001011011.` | `resolventcubic` | `(𝔏 ℚ) → (𝔏 ℚ)` | the resolvent cubic of a quartic: for the monic x⁴ + a x³ + b x² + c x + d it is y³ − b y² + (ac − 4d) y − (a²d − 4bd + c²), whose roots are α₁α₂ + α₃α₄, α₁α₃ + α₂α₄, α₁α₄ + α₂α₃ and which has the same discriminant as the quartic; [] unless the degree is 4 |
| `galoisgroup` | `.100001101001.` | `galoisgroup` | `(𝔏 ℚ) → (𝔏 (𝔏 ℕ))` | the Galois group of the splitting field of f over ℚ (f of degree ≤ 4; repeated roots are ignored) as a permutation group of its roots, up to relabelling of the roots: S₄, A₄, V₄, D₄, C₄ for an irreducible quartic (discriminant and resolvent cubic; D₄ against C₄ by Kappe–Warren), S₃ or C₃ for an irreducible cubic, C₂ for a quadratic, and for a reducible polynomial the group of the product of its factors (two quadratics with the same quadratic field give C₂, otherwise V₄ = C₂ × C₂); [] for degree ≥ 5 and for the zero polynomial |
| `ng_gl` | `.1000111110000.` |  | `ℤ → α` | outside the cases handled |
| `galoisname` | `.100001101100.` | `galoisname` | `(𝔏 ℚ) → 𝕊` | the isomorphism type of the Galois group of f (degree ≤ 4): "1", "C2", "C3", "S3", "V4" (the Klein four-group), "C4", "D4" (the dihedral group of order 8), "A4", "S4" |
| `galoisorder` | `.100001101101.` | `galoisorder` | `(𝔏 ℚ) → ℕ` | the order of the Galois group of f (degree ≤ 4) — the degree [K : ℚ] of the splitting field K of f over ℚ |
| `intermediatefielddegrees` | `.100001101110.` | `intermediatefielddegrees` | `(𝔏 ℚ) → (𝔏 ℕ)` | the degrees [F : ℚ] of the intermediate fields ℚ ⊆ F ⊆ K of the splitting field K of f (degree ≤ 4), one for each subgroup H of the Galois group G (the Galois correspondence: [F : ℚ] = |G|/|H|), ascending |

### The predicates on ℝ[i] — relations decided by logic (true, false, undetermined) (`lib/prove.imo`)

| spec | bin | human | class | meaning |
|:--:|:--|:--|:--|:--|
| `𝔮ᵘ` | `.1001000101110.` |  | `𝕊 → 𝔔` | a name whose definition is still a placeholder (unknown "x"): whoever reads this part of the statement demands it |
| `truth_rd` | `.10010110001.` |  | `Ω → 𝔒` | the truth of a statement in simplest form: ⋗ true, ⋖ false, ≖ neither (helper) |
| `prop` | `.10010110010.` | `prop` | `𝔹 → Ω` | a truth value as a statement: ⊤ is the statement true, ⊥ the statement false (canonical coercion 𝔹 → Ω) |
| `decide` | `.10010110011.` | `decide` | `Ω → 𝔹` | a statement as a truth value: ⊤ if it is true, ⊥ if it is false, ⍰ (undetermined) otherwise (canonical coercion Ω → 𝔹) |
| `∧Ω` | `.10010110100.` | `*`, `and`, `min` | `Ω → Ω → Ω` | and of two statements (simplified together) |
| `∨Ω` | `.10010110101.` | `+`, `or`, `max` | `Ω → Ω → Ω` | or of two statements (simplified together) |
| `¬Ω` | `.10010110110.` | `not (prefix)` | `Ω → Ω` | negation of a statement (simplified) |
| `⇒Ω` | `.10010110111.` | `implies` | `Ω → Ω → Ω` | implication between statements (simplified together) |
| `⇔Ω` | `.10010111000.` | `iff` | `Ω → Ω → Ω` | equivalence of statements (simplified together) |
| `code_rd` | `.10010111001.` |  | `Ω → 𝔔`<br>`(Cls α) → 𝔔` | the code of a statement (a statement is its code; helper of the compiler) |
| `evʷ` | `.1000111000000.` |  | `(𝔓 𝔹 ℚ[i]) → (𝔓 𝔹 ℚ[i]) → (𝔓 𝔹 ℚ[i])` | a power with a whole exponent of at most 4096 in absolute value; 0 has no negative power here |

### The simplifier — every statement reduced to its simplest form (`lib/solve.imo`)

| spec | bin | human | class | meaning |
|:--:|:--|:--|:--|:--|
| `spl_sv` | `.1000011111101.` |  | `ℚ[i] → 𝔹` | … that conj, re and im split: not the domain 8 of the values that are not numbers |
| `dj_sv` | `.110100001000.` |  | `α → (𝔏 α)` | the alternatives |
| `simplify′` | `.111110001.` |  | `(𝔏 (𝔓 𝔇 𝔔)) → 𝔔 → Ω` | the simplest form of the statement ξ (a code), given the table ε of the definitions it uses |

### Classes as decoding keys (`lib/codec.imo`)

| spec | bin | human | class | meaning |
|:--:|:--|:--|:--|:--|
| `asz2` | `.100010001110.` |  | `ℤ[i] → ℤ²` | the key ℤ²: a Gaussian integer a + b·i read as the pair (a, b) — the identity on the string (an automatic coercion, cost 1) |
| `asstr2` | `.100010001111.` |  | `ℤ[i] → 𝕊²` | the key String²: a Gaussian integer read as a pair of strings — the identity on the string (an automatic coercion, cost 1) |
| `pairz` | `.100001111010.` | `pairz` | `ℤ → ℤ → ℤ²` | pairz(a, b): the ordered pair (a, b) of integers, stored as the Gaussian integer a + b·i |
| `fstz` | `.100001111011.` | `fstz` | `ℤ² → ℤ` | the first component a of the pair (a, b) = a + b·i: the real part |
| `sndz` | `.100001111100.` | `sndz` | `ℤ² → ℤ` | the second component b: the imaginary part |
| `addz2` | `.100001111101.` | `+` | `ℤ² → ℤ² → ℤ²` | (a, b) + (c, d) = (a + c, b + d): the sum of the Gaussian integers |
| `subz2` | `.100001111110.` | `-` | `ℤ² → ℤ² → ℤ²` | (a, b) − (c, d) |
| `negz2` | `.100001111111.` | `- (prefix)` | `ℤ² → ℤ²` | −(a, b) |
| `scalez2` | `.100010000000.` | `*` | `ℤ → ℤ² → ℤ²` | k·(a, b) = (k a, k b): an integer times the Gaussian integer |
| `eqz2` | `.100010000001.` | `==` | `ℤ² → ℤ² → 𝔹` | (a, b) = (c, d) |
| `gaussian` | `.100010000010.` | `gaussian` | `ℤ² → ℤ[i]`<br>`𝕊² → ℤ[i]` | the same binary string read as the Gaussian integer (the identity: the key changes, the string does not) |
| `fracz` | `.100010000011.` | `fracz` | `ℤ² → ℚ` | the pair (a, b) decoded as the fraction a/b (0 for b = 0, as x ÷ 0 = 0) |
| `qpair` | `.100010000100.` | `qpair` | `ℚ → ℤ²` | the rational p/q in lowest terms with q > 0 encoded as the pair (p, q); fracz (qpair x) = x |
| `strnat` | `.100010000101.` | `strnat` | `𝕊 → ℕ` | the natural number that codes a string (bijective base 1114112; "" is 0) |
| `natstr` | `.100010000110.` | `natstr` | `ℕ → 𝕊` | the string coded by a natural number (the inverse of strnat); the absolute value of an integer is taken first by strfst / strsnd |
| `strpair` | `.100010000111.` | `strpair` | `𝕊 → 𝕊 → 𝕊²` | strpair(s, t): the pair of strings (s, t) stored as one binary string, the Gaussian integer strnat(s) + strnat(t)·i |
| `strfst` | `.100010001000.` | `strfst` | `𝕊² → 𝕊` | the first string of a pair: the string coded by |real part| |
| `strsnd` | `.100010001001.` | `strsnd` | `𝕊² → 𝕊` | the second string of a pair: the string coded by |imaginary part| |
| `showz` | `.100010001010.` | `decode` | `ℤ[i] → 𝕊` | the default key: a Gaussian integer as text, 1 - 6*i (an unascribed binary string is a Gaussian integer) |
| `showz2` | `.100010001011.` | `decode` | `ℤ² → 𝕊` | the pair as text:  (1, -6) |
| `showstr2` | `.100010001100.` | `decode` | `𝕊² → 𝕊` | a pair of strings as text, each in double quotes (no escapes):  ("Hello, world!", "Welcome to i - 1!") |
| `parsebits` | `.100010001101.` | `parsebits` | `𝕊 → ℤ[i]` | the Gaussian integer written by a string of 1 and 0 (most significant digit first; `bits` is the inverse): "110101" is 1 − 6i |

### Lists, more: folds, scans, searching, sorting, combinatorics, combinators (`lib/lists.imo`)

| spec | bin | human | class | meaning |
|:--:|:--|:--|:--|:--|
| `ident` | `.100010010000.` | `ident` | `α → α` | the identity function |
| `const` | `.100010010001.` | `const` | `α → β → α` | const x y = x |
| `flip` | `.100010010010.` | `flip` | `(α → β → γ) → β → α → γ` | flip f x y = f y x |
| `compose` | `.100010010011.` | `compose` | `(β → γ) → (α → β) → α → γ` | compose f g x = f (g x) |
| `curry` | `.100010010100.` | `curry` | `((𝔓 α β) → γ) → α → β → γ` | curry f x y = f (pair x y) |
| `uncurry` | `.100010010101.` | `uncurry` | `(α → β → γ) → (𝔓 α β) → γ` | uncurry f p = f (fst p) (snd p) |
| `swap` | `.100010010110.` | `swap` | `(𝔓 α β) → (𝔓 β α)` | swap (a, b) = (b, a) |
| `bimap` | `.100010010111.` | `bimap` | `(α → γ) → (β → δ) → (𝔓 α β) → (𝔓 γ δ)` | bimap f g (a, b) = (f a, g b) |
| `until` | `.100010011000.` | `until` | `(α → 𝔹) → (α → α) → α → α` | the first of x, f x, f (f x), … for which p holds |
| `applyn` | `.100010011010.` | `applyn` | `ℕ → (α → α) → α → α` | applyn n f x = f (f (… x)) with n applications |
| `init` | `.100010011011.` | `init` | `(𝔏 α) → (𝔏 α)` | all but the last element |
| `takewhile` | `.100010011100.` | `takewhile` | `(α → 𝔹) → (𝔏 α) → (𝔏 α)` | the longest prefix whose elements satisfy p |
| `dropwhile` | `.100010011101.` | `dropwhile` | `(α → 𝔹) → (𝔏 α) → (𝔏 α)` | the rest after takewhile |
| `span` | `.100010011110.` | `span` | `(α → 𝔹) → (𝔏 α) → (𝔓 (𝔏 α) (𝔏 α))` | span p xs = (takewhile p xs, dropwhile p xs) |
| `partition` | `.100010011111.` | `partition` | `(α → 𝔹) → (𝔏 α) → (𝔓 (𝔏 α) (𝔏 α))` | (the elements that satisfy p, the others), each in order |
| `splitat` | `.100010100001.` | `splitat` | `ℕ → (𝔏 α) → (𝔓 (𝔏 α) (𝔏 α))` | splitat n xs = (take n xs, drop n xs), computed in one pass |
| `tails` | `.100010100010.` | `tails` | `(𝔏 α) → (𝔏 (𝔏 α))` | the suffixes: [1,2] → [[1,2],[2],[]] |
| `inits` | `.100010100011.` | `inits` | `(𝔏 α) → (𝔏 (𝔏 α))` | the prefixes: [1,2] → [[],[1],[1,2]] |
| `rotate` | `.100010100100.` | `rotate` | `ℕ → (𝔏 α) → (𝔏 α)` | rotate left by n places (n mod length) |
| `chunks` | `.100010100110.` | `chunks` | `ℕ → (𝔏 α) → (𝔏 (𝔏 α))` | consecutive pieces of n elements (the last may be shorter); n = 0 gives [] |
| `windows` | `.100010100111.` | `windows` | `ℕ → (𝔏 α) → (𝔏 (𝔏 α))` | the sublists of n consecutive elements |
| `foldl₁` | `.100010101000.` | `foldl1` | `(α → α → α) → (𝔏 α) → α` | foldl without a start value, for a list that is not empty |
| `foldr₁` | `.100010101001.` | `foldr1` | `(α → α → α) → (𝔏 α) → α` | foldr without a start value, for a list that is not empty |
| `scanl` | `.100010101010.` | `scanl` | `(β → α → β) → β → (𝔏 α) → (𝔏 β)` | the running folds from the left: scanl f z [a,b] = [z, f z a, f (f z a) b] |
| `scanl₁` | `.100010101011.` | `scanl1` | `(α → α → α) → (𝔏 α) → (𝔏 α)` | scanl without a start value |
| `scanr` | `.100010101100.` | `scanr` | `(α → β → β) → β → (𝔏 α) → (𝔏 β)` | the running folds from the right |
| `unfoldr` | `.100010101101.` | `unfoldr` | `(β → (𝔏 (𝔓 α β))) → β → (𝔏 α)` | unfoldr f s: f s is [] (stop) or [pair(x, s′)] (emit x, go on from s′) |
| `concatmap` | `.100010101110.` | `concatmap` | `(α → (𝔏 β)) → (𝔏 α) → (𝔏 β)` | map then concatenate |
| `intersperse` | `.100010101111.` | `intersperse` | `α → (𝔏 α) → (𝔏 α)` | put x between the elements |
| `intercalate` | `.100010110000.` | `intercalate` | `(𝔏 α) → (𝔏 (𝔏 α)) → (𝔏 α)` | join lists with a separator list |
| `count` | `.100010110001.` | `count` | `(α → 𝔹) → (𝔏 α) → ℕ` | the number of elements that satisfy p |
| `zipwith3` | `.100010110010.` | `zipwith3` | `(α → β → γ → δ) → (𝔏 α) → (𝔏 β) → (𝔏 γ) → (𝔏 δ)` | zipwith with three lists |
| `zip3` | `.100010110011.` | `zip3` | `(𝔏 α) → (𝔏 β) → (𝔏 γ) → (𝔏 (𝔓 α (𝔓 β γ)))` | zip with three lists: pair(a, pair(b, c)) |
| `unzip` | `.100010110100.` | `unzip` | `(𝔏 (𝔓 α β)) → (𝔓 (𝔏 α) (𝔏 β))` | a list of pairs as a pair of lists |
| `transposel` | `.100010110111.` | `transposel` | `(𝔏 (𝔏 α)) → (𝔏 (𝔏 α))` | the transposed rows, rows may differ in length (as in Haskell) |
| `cartesian` | `.100010111000.` | `cartesian` | `(𝔏 α) → (𝔏 β) → (𝔏 (𝔓 α β))` | all pairs (a, b), a from the first list, in order |
| `lookupby` | `.100010111001.` | `lookupby` | `(α → α → 𝔹) → α → (𝔏 (𝔓 α β)) → (𝔏 β)` | the value of the first pair whose key is equal (the given equality) to x, as a list of at most one element |
| `lookup` | `.100010111010.` | `lookup` | `ℚ[i] → (𝔏 (𝔓 ℚ[i] β)) → (𝔏 β)` | lookup with ≐: the value for the key x as a list of at most one element |
| `elemby` | `.100010111011.` | `elemby` | `(α → α → 𝔹) → α → (𝔏 α) → 𝔹` | membership with a given equality |
| `findindex` | `.100010111101.` | `findindex` | `(α → 𝔹) → (𝔏 α) → (𝔏 ℕ)` | the index of the first element that satisfies p, as a list of at most one element |
| `find` | `.100010111110.` | `find` | `(α → 𝔹) → (𝔏 α) → (𝔏 α)` | the first element that satisfies p, as a list of at most one element |
| `nubby` | `.100010111111.` | `nubby` | `(α → α → 𝔹) → (𝔏 α) → (𝔏 α)` | drop repeated elements (the given equality), keeping the first of each |
| `deleteby` | `.100011000000.` | `deleteby` | `(α → α → 𝔹) → α → (𝔏 α) → (𝔏 α)` | delete the first element equal to x |
| `unionby` | `.100011000001.` | `unionby` | `(α → α → 𝔹) → (𝔏 α) → (𝔏 α) → (𝔏 α)` | the first list, then what is new in the second |
| `intersectby` | `.100011000010.` | `intersectby` | `(α → α → 𝔹) → (𝔏 α) → (𝔏 α) → (𝔏 α)` | the elements of the first list that occur in the second |
| `diffby` | `.100011000011.` | `diffby` | `(α → α → 𝔹) → (𝔏 α) → (𝔏 α) → (𝔏 α)` | the elements of the first list that do not occur in the second |
| `groupby` | `.100011000100.` | `groupby` | `(α → α → 𝔹) → (𝔏 α) → (𝔏 (𝔏 α))` | group adjacent elements that are equal to the first of the group |
| `isprefixby` | `.100011000101.` | `isprefixby` | `(α → α → 𝔹) → (𝔏 α) → (𝔏 α) → 𝔹` | is the first list a prefix of the second (the given equality) |
| `issuffixby` | `.100011000110.` | `issuffixby` | `(α → α → 𝔹) → (𝔏 α) → (𝔏 α) → 𝔹` | is the first list a suffix of the second |
| `isinfixby` | `.100011000111.` | `isinfixby` | `(α → α → 𝔹) → (𝔏 α) → (𝔏 α) → 𝔹` | is the first list a sublist (contiguous) of the second |
| `mergeby` | `.100011001000.` | `mergeby` | `(α → α → 𝔹) → (𝔏 α) → (𝔏 α) → (𝔏 α)` | merge two lists that are sorted by le (stable) |
| `sortby` | `.100011001001.` | `sortby` | `(α → α → 𝔹) → (𝔏 α) → (𝔏 α)` | stable merge sort for any order le (le a b: a may stay before b) |
| `insertby` | `.100011001010.` | `insertby` | `(α → α → 𝔹) → α → (𝔏 α) → (𝔏 α)` | insert into a list that is sorted by le |
| `maximumby` | `.100011001011.` | `maximumby` | `(α → α → 𝔹) → (𝔏 α) → α` | the greatest element for the order le (the last of equal ones) |
| `minimumby` | `.100011001100.` | `minimumby` | `(α → α → 𝔹) → (𝔏 α) → α` | the least element for the order le (the first of equal ones) |
| `maximum` | `.100011001101.` | `maximum` | `(𝔏 ℕ) → ℕ`<br>`(𝔏 ℤ) → ℤ`<br>`(𝔏 ℚ) → ℚ` | the greatest element of a list of real numbers |
| `minimum` | `.100011001110.` | `minimum` | `(𝔏 ℕ) → ℕ`<br>`(𝔏 ℤ) → ℤ`<br>`(𝔏 ℚ) → ℚ` | the least element of a list of real numbers |
| `subsequences` | `.100011010000.` | `subsequences` | `(𝔏 α) → (𝔏 (𝔏 α))` | all 2ⁿ sublists (not necessarily contiguous): [1,2] → [[],[1],[2],[1,2]] |
| `permutations` | `.100011010010.` | `permutations` | `(𝔏 α) → (𝔏 (𝔏 α))` | all n! orderings, in the order of first choice: [1,2,3] → [[1,2,3],[1,3,2],[2,1,3],…] |
| `combinations` | `.100011010100.` | `combinations` | `ℕ → (𝔏 α) → (𝔏 (𝔏 α))` | the k-element sublists in order: combinations 2 [1,2,3] = [[1,2],[1,3],[2,3]] |
| `cycle` | `.100011010101.` | `cycle` | `(𝔏 α) → (𝔖 α)` | the list repeated endlessly (a stream); the empty list stays empty |
| `sumsq` | `.100011010110.` | `sumsq` | `(𝔏 ℚ[i]) → ℚ[i]` | the sum of squares |
| `dotl` | `.100011010111.` | `dotl` | `(𝔏 ℚ[i]) → (𝔏 ℚ[i]) → ℚ[i]` | the dot product of two lists of numbers (the shorter one decides the length) |
| `mean` | `.100011011000.` | `mean` | `(𝔏 ℚ[i]) → ℚ[i]` | the arithmetic mean (0 for the empty list) |
| `tally` | `.100011011001.` | `tally` | `(𝔏 ℚ) → (𝔏 (𝔓 ℚ ℕ))` | [(x, how many times x occurs)] in increasing order of x |

### Characters and strings: case, splitting, searching, padding, bases, Roman numerals (`lib/strings.imo`)

| spec | bin | human | class | meaning |
|:--:|:--|:--|:--|:--|
| `isdigit` | `.100011011010.` | `isdigit` | `𝕮 → 𝔹` | 0–9 |
| `isuppercase` | `.100011011011.` | `isuppercase` | `𝕮 → 𝔹` | an upper-case letter (ASCII, Latin-1, Greek, Cyrillic) |
| `islowercase` | `.100011011100.` | `islowercase` | `𝕮 → 𝔹` | a lower-case letter (ASCII, Latin-1 with ß and ÿ, Greek with ς, Cyrillic) |
| `isalpha` | `.100011011101.` | `isalpha` | `𝕮 → 𝔹` | a letter |
| `isalnum` | `.100011011110.` | `isalnum` | `𝕮 → 𝔹` | a letter or a digit |
| `isspace` | `.100011011111.` | `isspace` | `𝕮 → 𝔹` | white space: tab, line feed, vertical tab, form feed, carriage return, space, no-break space, U+2000–U+200A, U+3000 |
| `ispunct` | `.100011100000.` | `ispunct` | `𝕮 → 𝔹` | an ASCII punctuation mark or symbol |
| `upper` | `.100011100010.` | `upper` | `𝕮 → 𝕮` | the upper-case form of a letter (other characters stay) |
| `lower` | `.100011100011.` | `lower` | `𝕮 → 𝕮` | the lower-case form of a letter (other characters stay) |
| `toupper` | `.100011100100.` | `toupper` | `𝕊 → 𝕊` | every letter in upper case |
| `tolower` | `.100011100101.` | `tolower` | `𝕊 → 𝕊` | every letter in lower case |
| `capitalize` | `.100011100110.` | `capitalize` | `𝕊 → 𝕊` | the first letter in upper case, the others in lower case |
| `ltrim` | `.100011100111.` | `ltrim` | `𝕊 → 𝕊` | without leading white space |
| `rtrim` | `.100011101000.` | `rtrim` | `𝕊 → 𝕊` | without trailing white space |
| `trim` | `.100011101001.` | `trim` | `𝕊 → 𝕊` | without leading and trailing white space |
| `startswith` | `.100011101010.` | `startswith` | `𝕊 → 𝕊 → 𝔹` | startswith s p: does s begin with p |
| `endswith` | `.100011101011.` | `endswith` | `𝕊 → 𝕊 → 𝔹` | endswith s p: does s end with p |
| `contains` | `.100011101100.` | `contains` | `𝕊 → 𝕊 → 𝔹` | contains s p: does p occur in s |
| `indexof` | `.100011101101.` | `indexof` | `𝕊 → 𝕊 → (𝔏 ℕ)` | indexof s p: the index of the first occurrence of p in s, as a list of at most one element |
| `replace` | `.100011101111.` | `replace` | `𝕊 → 𝕊 → 𝕊 → 𝕊` | replace s p r: every non-overlapping occurrence of p in s (from the left) becomes r; an empty p changes nothing |
| `split` | `.100011110000.` | `split` | `𝕮 → 𝕊 → (𝔏 𝕊)` | split c s: the fields between the characters c (empty fields kept): split ',' "a,,b" = ["a", "", "b"] |
| `splitstr` | `.100011110010.` | `splitstr` | `𝕊 → 𝕊 → (𝔏 𝕊)` | splitstr p s: the fields between the occurrences of the string p (an empty p gives [s]) |
| `words` | `.100011110011.` | `words` | `𝕊 → (𝔏 𝕊)` | the words: maximal runs of characters that are not white space |
| `unwords` | `.100011110100.` | `unwords` | `(𝔏 𝕊) → 𝕊` | the words joined by single spaces |
| `lines` | `.100011110101.` | `lines` | `𝕊 → (𝔏 𝕊)` | the lines (the line feed ends a line, it is not part of it; a final line feed starts no new line) |
| `padleft` | `.100011110110.` | `padleft` | `ℕ → 𝕮 → 𝕊 → 𝕊` | padleft n c s: s with c in front up to length n |
| `padright` | `.100011110111.` | `padright` | `ℕ → 𝕮 → 𝕊 → 𝕊` | padright n c s: s with c behind it up to length n |
| `padcenter` | `.100011111000.` | `padcenter` | `ℕ → 𝕮 → 𝕊 → 𝕊` | padcenter n c s: s between c's up to length n (the extra one goes to the right) |
| `repeatstr` | `.100011111001.` | `repeatstr` | `ℕ → 𝕊 → 𝕊` | the string n times |
| `ispalindrome` | `.100011111010.` | `ispalindrome` | `𝕊 → 𝔹` | reads the same backwards |
| `isanagram` | `.100011111011.` | `isanagram` | `𝕊 → 𝕊 → 𝔹` | the same letters (case and white space ignored) |
| `caesar` | `.100011111100.` | `caesar` | `ℤ → 𝕊 → 𝕊` | caesar k s: every ASCII letter moved k places along the alphabet (cyclically), other characters stay |
| `digitchar` | `.100011111110.` | `digitchar` | `ℕ → 𝕮` |  |
| `showbase` | `.100100000000.` | `showbase` | `ℕ → ℕ → 𝕊` | showbase n b: n written in base b (2 ≤ b ≤ 36), most significant digit first |
| `hex` | `.100100000001.` | `hex` | `ℕ → 𝕊` | n in base 16 |
| `octal` | `.100100000010.` | `octal` | `ℕ → 𝕊` | n in base 8 |
| `binary` | `.100100000011.` | `binary` | `ℕ → 𝕊` | n in base 2 |
| `digitval` | `.100100000100.` | `digitval` | `𝕮 → (𝔏 ℕ)` | the value of a digit character (0–9, a–z, A–Z as 10 … 35), as a list of at most one element |
| `readbase` | `.100100000101.` | `readbase` | `ℕ → 𝕊 → (𝔏 ℕ)` | readbase b s: the number written in base b, if s is non-empty and made of digits below b (a list of at most one element) |
| `readnat` | `.100100000110.` | `readnat` | `𝕊 → (𝔏 ℕ)` | a decimal natural number, if the string is non-empty and made of digits (a list of at most one element) |
| `readint` | `.100100000111.` | `readint` | `𝕊 → (𝔏 ℤ)` | a decimal integer with an optional sign, as a list of at most one element |
| `romantable` | `.100100001000.` | `romantable` | `(𝔏 (𝔓 ℕ 𝕊))` |  |
| `roman` | `.100100001010.` | `roman` | `ℕ → 𝕊` | the Roman numeral of n (1 ≤ n ≤ 3999; larger n repeat M, 0 gives the empty string) |
| `fromroman` | `.100100001100.` | `fromroman` | `𝕊 → ℕ` | the value of a Roman numeral written as roman writes it (0 for the empty string) |
| `levenshtein` | `.100100001111.` | `levenshtein` | `𝕊 → 𝕊 → ℕ` | the edit distance: the fewest insertions, deletions and substitutions that turn one string into the other |
| `rle` | `.100100010000.` | `rle` | `𝕊 → 𝕊` | run-length encoding: "aaab" → "3a1b" (the count in decimal, then the character; digits in the text are not allowed) |
| `unrle` | `.100100010001.` | `unrle` | `𝕊 → 𝕊` | the inverse of rle |

### Containers as binary tries over the base i−1 digits: dictionaries, finite sets, multisets, heaps, queues (`lib/dict.imo`)

| spec | bin | human | class | meaning |
|:--:|:--|:--|:--|:--|
| `emptydict` | `.100100101001.` | `emptydict` | `(Dict α)` | the dictionary without entries |
| `dput` | `.100100101010.` | `dput` | `ℤ[i] → α → (Dict α) → (Dict α)` | dput k v d: d with the key k bound to v |
| `dget` | `.100100101011.` | `dget` | `ℤ[i] → (Dict α) → (𝔏 α)` | the value of the key, as a list of at most one element |
| `dgetd` | `.100100101100.` | `dgetd` | `ℤ[i] → α → (Dict α) → α` | dgetd k default d: the value of k, or the default |
| `dhas` | `.100100101101.` | `dhas` | `ℤ[i] → (Dict α) → 𝔹` | is the key bound |
| `ddel` | `.100100101110.` | `ddel` | `ℤ[i] → (Dict α) → (Dict α)` | d without the key |
| `dsize` | `.100100101111.` | `dsize` | `(Dict α) → ℕ` | the number of entries |
| `disempty` | `.100100110000.` | `disempty` | `(Dict α) → 𝔹` | no entries |
| `ditems` | `.100100110001.` | `ditems` | `(Dict α) → (𝔏 (𝔓 ℤ[i] α))` | the entries (key, value) in trie order (the least significant digit of the key decides first) |
| `dkeys` | `.100100110010.` | `dkeys` | `(Dict α) → (𝔏 ℤ[i])` | the keys in trie order |
| `dvals` | `.100100110011.` | `dvals` | `(Dict α) → (𝔏 α)` | the values in trie order |
| `dfromlist` | `.100100110100.` | `dfromlist` | `(𝔏 (𝔓 ℤ[i] α)) → (Dict α)` | the dictionary of a list of pairs (a later pair wins over an earlier one with the same key) |
| `dmap` | `.100100110101.` | `dmap` | `(α → β) → (Dict α) → (Dict β)` | apply f to every value |
| `dfilter` | `.100100110110.` | `dfilter` | `(α → 𝔹) → (Dict α) → (Dict α)` | keep the entries whose value satisfies p |
| `dfoldr` | `.100100110111.` | `dfoldr` | `(α → β → β) → β → (Dict α) → β` | fold the values (in trie order) |
| `dwith` | `.100100111000.` | `dwith` | `(α → α → α) → ℤ[i] → α → (Dict α) → (Dict α)` | dwith f k v d: bind k to v, or to f v old when k is already bound |
| `dupdate` | `.100100111001.` | `dupdate` | `(α → α) → ℤ[i] → (Dict α) → (Dict α)` | apply f to the value of k when k is bound (otherwise nothing changes) |
| `dunion` | `.100100111010.` | `dunion` | `(Dict α) → (Dict α) → (Dict α)` | all entries of both; the first dictionary wins on a common key |
| `dunionwith` | `.100100111011.` | `dunionwith` | `(α → α → α) → (Dict α) → (Dict α) → (Dict α)` | dunionwith f a b: on a common key the value is f (value in a) (value in b) |
| `dinter` | `.100100111100.` | `dinter` | `(Dict α) → (Dict α) → (Dict α)` | the entries of the first whose key is also in the second |
| `ddiff` | `.100100111101.` | `ddiff` | `(Dict α) → (Dict α) → (Dict α)` | the entries of the first whose key is not in the second |
| `deq` | `.100100111110.` | `deq` | `(α → α → 𝔹) → (Dict α) → (Dict α) → 𝔹` | the same keys and equal values (equality of values given) |
| `dfromvals` | `.100100111111.` | `dfromvals` | `(𝔏 α) → (Dict α)` | the dictionary of a list: the key of the k-th element is k (an array) |
| `dtovals` | `.100101000000.` | `dtovals` | `(Dict α) → (𝔏 α)` | the values of the keys 0, 1, 2, … up to the size (the inverse of dfromvals) |
| `dkput` | `.101011011010.` |  | `𝔇 → α → (Dict α) → (Dict α)` | dkput digits v d |
| `dkwith` | `.101011011101.` |  | `(α → α → α) → 𝔇 → α → (Dict α) → (Dict α)` | dkwith f digits v d: bind to v, or to f v old |
| `skey` | `.101011011111.` |  | `𝕊 → 𝔇` | the code of a string as a digit string (prefix-free, so a trie keyed by it holds strings) |
| `ukchar` | `.101011100000.` |  | `𝔇 → (𝔓 𝔇 𝔇)` | the digits of the first character of a code and the rest |
| `unskey` | `.101011100001.` |  | `𝔇 → 𝕊` | the string of a code |
| `dputs` | `.100101000001.` | `dputs` | `𝕊 → α → (Dict α) → (Dict α)` | dput with a string key |
| `dgets` | `.100101000010.` | `dgets` | `𝕊 → (Dict α) → (𝔏 α)` | dget with a string key |
| `dhass` | `.100101000011.` | `dhass` | `𝕊 → (Dict α) → 𝔹` | dhas with a string key |
| `ddels` | `.100101000100.` | `ddels` | `𝕊 → (Dict α) → (Dict α)` | ddel with a string key |
| `dkeyss` | `.100101000101.` | `dkeyss` | `(Dict α) → (𝔏 𝕊)` | the keys of a dictionary with string keys |
| `emptyfset` | `.100101000110.` | `emptyfset` | `FSet` | the empty finite set |
| `fsadd` | `.100101000111.` | `fsadd` | `ℤ[i] → FSet → FSet` | the set with one more element |
| `fsdel` | `.100101001000.` | `fsdel` | `ℤ[i] → FSet → FSet` | the set without the element |
| `fshas` | `.100101001001.` | `fshas` | `ℤ[i] → FSet → 𝔹` | membership |
| `fssize` | `.100101001010.` | `fssize` | `FSet → ℕ` | the number of elements |
| `fsempty` | `.100101001011.` | `fsempty` | `FSet → 𝔹` | no elements |
| `fselems` | `.100101001100.` | `fselems` | `FSet → (𝔏 ℤ[i])` | the elements in trie order |
| `fsfromlist` | `.100101001101.` | `fsfromlist` | `(𝔏 ℤ[i]) → FSet` | the set of the elements of a list |
| `fsunion` | `.100101001110.` | `fsunion` | `FSet → FSet → FSet` | A ∪ B |
| `fsinter` | `.100101001111.` | `fsinter` | `FSet → FSet → FSet` | A ∩ B |
| `fsdiff` | `.100101010000.` | `fsdiff` | `FSet → FSet → FSet` | A ∖ B |
| `fssubset` | `.100101010001.` | `fssubset` | `FSet → FSet → 𝔹` | A ⊆ B |
| `fseq` | `.100101010010.` | `fseq` | `FSet → FSet → 𝔹` | A = B |
| `fsfilter` | `.100101010011.` | `fsfilter` | `(ℤ[i] → 𝔹) → FSet → FSet` | the elements that satisfy p |
| `fsmap` | `.100101010100.` | `fsmap` | `(ℤ[i] → ℤ[i]) → FSet → FSet` | the set of the images |
| `fspowerset` | `.100101010101.` | `fspowerset` | `FSet → (𝔏 FSet)` | all 2ⁿ subsets, as a list (the empty set first) |
| `emptybag` | `.100101010110.` | `emptybag` | `Bag` | the empty multiset |
| `bagadd` | `.100101010111.` | `bagadd` | `ℤ[i] → ℕ → Bag → Bag` | bagadd x n b: n more copies of x |
| `bagcount` | `.100101011000.` | `bagcount` | `ℤ[i] → Bag → ℕ` | the multiplicity of x |
| `bagsize` | `.100101011001.` | `bagsize` | `Bag → ℕ` | the number of elements with multiplicity |
| `bagfromlist` | `.100101011010.` | `bagfromlist` | `(𝔏 ℤ[i]) → Bag` | the multiset of the elements of a list |
| `bagitems` | `.100101011011.` | `bagitems` | `Bag → (𝔏 (𝔓 ℤ[i] ℕ))` | (element, multiplicity) pairs in trie order |
| `bagunion` | `.100101011100.` | `bagunion` | `Bag → Bag → Bag` | multiplicities add |
| `bagdel` | `.100101011101.` | `bagdel` | `ℤ[i] → ℕ → Bag → Bag` | bagdel x n b: n fewer copies of x (not below zero; no entry is left at zero) |
| `emptyheap` | `.100101100001.` | `emptyheap` | `(Heap α)` | the empty priority queue |
| `hpush` | `.100101100010.` | `hpush` | `ℚ → α → (Heap α) → (Heap α)` | hpush priority value h: h with one more entry |
| `hpeek` | `.100101100011.` | `hpeek` | `(Heap α) → (𝔏 (𝔓 ℚ α))` | the entry with the smallest priority (the earliest pushed of equal ones is not guaranteed), as a list of at most one element |
| `hpop` | `.100101100100.` | `hpop` | `(Heap α) → (Heap α)` | the heap without its smallest entry |
| `hsize` | `.100101100101.` | `hsize` | `(Heap α) → ℕ` | the number of entries |
| `hempty` | `.100101100110.` | `hempty` | `(Heap α) → 𝔹` | no entries |
| `hfromlist` | `.100101100111.` | `hfromlist` | `(𝔏 (𝔓 ℚ α)) → (Heap α)` | the heap of a list of (priority, value) pairs |
| `htolist` | `.100101101000.` | `htolist` | `(Heap α) → (𝔏 (𝔓 ℚ α))` | all entries by increasing priority (heap sort) |
| `emptyqueue` | `.100101101001.` | `emptyqueue` | `(Queue α)` | the empty queue |
| `qpush` | `.100101101010.` | `qpush` | `α → (Queue α) → (Queue α)` | add at the back |
| `qpeek` | `.100101101100.` | `qpeek` | `(Queue α) → (𝔏 α)` | the front element, as a list of at most one element |
| `qpop` | `.100101101101.` | `qpop` | `(Queue α) → (Queue α)` | the queue without its front element |
| `qsize` | `.100101101110.` | `qsize` | `(Queue α) → ℕ` | the number of elements |
| `qempty` | `.100101101111.` | `qempty` | `(Queue α) → 𝔹` | no elements |
| `qtolist` | `.100101110000.` | `qtolist` | `(Queue α) → (𝔏 α)` | the elements from the front to the back |
| `qfromlist` | `.100101110001.` | `qfromlist` | `(𝔏 α) → (Queue α)` | the queue of a list, its first element at the front |
| `chuppers` | `.101011110001.` |  | `𝕊` | A–Z, À–Ö, Ø–Þ, Α–Ρ, Σ–Ω, А–Я |
| `chlowers` | `.101011110010.` |  | `𝕊` | a–z, à–ö, ø–þ, α–ρ, σ–ω, а–я, ß, ÿ, ς |
| `chpuncts` | `.101011110100.` |  | `𝕊` | the punctuation of the tokenizer |
| `chopchars` | `.101011110101.` |  | `𝕊` | the characters that make operators in the tokenizer |
| `chextras` | `.101011110110.` |  | `𝕊` | apostrophe, prime and the subscript digits: they may be inside an identifier |
| `chspaces` | `.101011110111.` |  | `(𝔏 ℕ)` | tab, line feed, vertical tab, form feed, carriage return, space, no-break space, U+2000–U+200A, U+3000 |
| `chclass` | `.101011100101.` |  | `𝕮 → Chclass` | the class of a character |

### Terms: variables, numbers and applications, with equality, a total order, substitution and matching (`lib/term.imo`)

| spec | bin | human | class | meaning |
|:--:|:--|:--|:--|:--|
| `tvar` | `.100110000110.` |  | `ℕ → Term` | the variable with this index |
| `tapp` | `.100110000111.` |  | `ℕ → (𝔏 Term) → Term` | the symbol f applied to arguments |
| `tnum` | `.100110001000.` |  | `ℚ[i] → Term` | a number |
| `tconst` | `.100110001001.` |  | `ℕ → Term` | a symbol without arguments |
| `thead` | `.100110001111.` |  | `Term → ℕ` | the symbol of an application (0 for the others) |
| `targs` | `.100110010000.` |  | `Term → (𝔏 Term)` | the arguments of an application (none for the others) |
| `tisconst` | `.100110010001.` |  | `ℕ → Term → 𝔹` | is the term this symbol without arguments |
| `tishead` | `.100110010010.` |  | `ℕ → Term → 𝔹` | is the term an application of this symbol |
| `teq` | `.100100101000.` | `teq` | `Term → Term → 𝔹` | the same term |
| `qlt` | `.100110010101.` |  | `ℚ[i] → ℚ[i] → 𝔹` | the order on ℚ[i]: real part, then imaginary part |
| `idlt` | `.101011100010.` |  | `ℚ[i] → ℚ[i] → 𝔹` | the order on symbols: by their codes, digit by digit |
| `tlt` | `.100110010110.` | `tlt` | `Term → Term → 𝔹` | a total order on terms: numbers, then variables, then applications (by symbol, then argument by argument; a shorter list first) |
| `tsort` | `.100110011001.` |  | `(𝔏 Term) → (𝔏 Term)` | sorted by tlt |
| `tsize` | `.100100100000.` | `tsize` | `Term → ℕ` | the number of nodes |
| `tvars` | `.100110011011.` | `tvars` | `Term → (𝔏 ℕ)` | the variables, each once, in order of first occurrence |
| `tground` | `.100110011101.` | `tground` | `Term → 𝔹` | without variables |
| `tsubst` | `.100110011110.` |  | `(Dict Term) → Term → Term` | replace the variables that the substitution binds |
| `tmatch` | `.100110011111.` |  | `Term → Term → (Dict Term) → (𝔏 (Dict Term))` | match the pattern against the term, extending the substitution: [σ] or [] |
| `symid` | `.100110100010.` | `symid` | `𝕊 → ℕ` | the symbol (or variable) of a name: the code of the name (lib/dict.imo) read as a number, so that no arithmetic is done to make it |
| `symname` | `.100110100011.` | `symname` | `ℕ → 𝕊` | the name of a symbol |

### Reading and writing terms: a tokenizer, a precedence parser and a printer driven by a signature (`lib/parse.imo`)

| spec | bin | human | class | meaning |
|:--:|:--|:--|:--|:--|
| `istokpunct` | `.101011111010.` |  | `𝕮 → 𝔹` | ( ) , { } [ ] . |
| `tokenize` | `.100110101001.` | `tokenize` | `𝕊 → (𝔏 (𝔓 ℕ 𝕊))` | the tokens of a text |
| `readnum` | `.100110101010.` | `readnum` | `𝕊 → ℚ` | a decimal number: 12, 0.25 |
| `declentry` | `.100110110001.` |  | `𝕊 → (𝔏 (𝔓 𝕊 α))` | the entry that a declaration line makes, with its token: [] for a line that declares nothing |
| `mksig` | `.100110110011.` | `mksig` | `(𝔏 𝕊) → Sig` | a signature from declaration lines |
| `sdgetd` | `.101011100100.` |  | `𝕊 → α → (Dict α) → α` | the value of a string key, or a default |
| `sigmerge` | `.100110110101.` | `sigmerge` | `Sig → Sig → Sig` | the operators of both (the first signature wins on a token) |
| `sigfind` | `.100110110110.` |  | `Sig → 𝕊 → (𝔏 ℕ) → (𝔏 α)` | the first entry of a token whose kind is one of the numbers |
| `sigprint` | `.100110110111.` |  | `Sig → ℕ → (𝔏 α)` | the entry that prints a symbol |
| `parseterm` | `.100111000111.` | `parseterm` | `Sig → 𝕊 → (𝔏 Term)` | the term that a text denotes, as a maybe (all of the text must be used) |
| `tprec` | `.100111001000.` |  | `Sig → Term → ℕ` | how tightly a term binds when printed (atoms: 111001100) |
| `tprint` | `.100111001001.` | `tprint` | `Sig → Term → 𝕊` | the text of a term |

### Rewriting: the normal form of a term under rules, associative-commutative-idempotent operators and hooks (`lib/rewrite.imo`)

| spec | bin | human | class | meaning |
|:--:|:--|:--|:--|:--|
| `mkenv` | `.100111001111.` | `mkenv` | `Sig → (Dict (𝔏 α)) → (Dict (𝔏 β)) → (𝔏 𝕊) → ℕ → Env` |  |
| `symprops` | `.100111010101.` | `symprops` | `Env → ℕ → 𝕊` | the property letters of a symbol (A, C, I) |
| `acnorm` | `.100111010111.` |  | `Env → Term → Term` | flatten (A), sort (C), merge equal arguments (I); one argument left: that argument |
| `applyrule` | `.100111100000.` |  | `Env → α → Term → (𝔏 Term)` | apply one rule (⊗ lhs rhs) at the root of a term: a maybe |
| `nf` | `.100111100110.` |  | `Env → ℕ → Term → Term` | bottom-up: children first, the laws of the operator, then hooks and rules at the root until none applies (at most k steps in a row) |
| `normalize` | `.100111100111.` | `normalize` | `Env → Term → Term` | the normal form under the rules of the active theories |
| `mkrule` | `.100111101000.` | `mkrule` | `Sig → 𝕊 → (𝔏 α)` | "lhs ==> rhs" as a rule (a maybe) |
| `mkrules` | `.100111101010.` | `mkrules` | `Sig → (𝔏 𝕊) → (Dict (𝔏 α))` | the rule index of a list of lines (in order) |

### Boolean algebra by reduced ordered binary decision diagrams: every propositional formula has exactly one normal form (`lib/boolalg.imo`)

| spec | bin | human | class | meaning |
|:--:|:--|:--|:--|:--|
| `bt` | `.100111101110.` |  | `BDD` | the diagram of true |
| `bf` | `.100111101111.` |  | `BDD` | the diagram of false |
| `bn` | `.100111110000.` |  | `ℕ → BDD → BDD → BDD` | a node: test the atom v; lo if it is false, hi if it is true |
| `isbool` | `.101000000010.` |  | `Term → 𝔹` | is the root of the term a connective or a truth constant |
| `bnorm` | `.101000000100.` | `bnorm` | `(𝔏 Term) → (𝔏 Term)` |  |
| `bcanon` | `.101000001100.` | `bcanon` | `Term → Term` |  |
| `bdecide` | `.101000001101.` | `bdecide` | `Term → 𝔹` | ⊤ if the formula is a tautology, ⊥ if it is a contradiction, ⍰ otherwise |
| `boolpass` | `.101000001110.` | `boolpass` | `Term → Term` |  |
| `boolatoms` | `.101000001111.` |  | `Term → Term` | the formula with every atom passed through boolpass |

### Polynomials as normal forms of arithmetic terms, with the sign analysis that decides equations and inequalities (`lib/polynf.imo`)

| spec | bin | human | class | meaning |
|:--:|:--|:--|:--|:--|
| `mbefore` | `.101000100011.` |  | `(𝔏 α) → (𝔏 α) → 𝔹` | a monomial comes before another: higher degree first, then by atoms |
| `psubst` | `.101011111011.` |  | `(Term → Poly) → Poly → Poly` | replace every atom by a polynomial |
| `acdeep` | `.101000110010.` |  | `Env → Term → Term` | the laws of the operators applied everywhere, bottom-up |
| `monosign` | `.101000110101.` |  | `𝔹 → α → ℕ` | the sign of one term c·m: 2 non-negative, 1 non-positive, 4 unknown (a zero-degree term is a number) |
| `pfsign′` | `.101101110001.` |  | `Env → Poly → ℕ` | the sign by the signs of the monomials: 3 positive, 2 non-negative, 1 non-positive, 0 negative, 4 unknown (a polynomial that is not zero) |
| `pfsign` | `.101000111000.` |  | `Env → Poly → ℕ` | the sign of a polynomial that is not zero: by its monomials, and for polynomials of degree 2 by an exact positive semidefiniteness test (lib/psd.imo) |
| `hasconst` | `.101000111010.` |  | `Poly → 𝔹` | is there a term of degree 0 (it comes last) |

### Linear arithmetic by Fourier–Motzkin elimination, and Boolean simplification modulo the order of the numbers (DPLL(T) with diagrams) (`lib/fm.imo`)

| spec | bin | human | class | meaning |
|:--:|:--|:--|:--|:--|
| `pcoef` | `.101001110100.` |  | `Poly → (𝔏 α) → ℚ[i]` | the coefficient of a monomial in a polynomial |
| `pmonos` | `.101001110101.` |  | `Poly → (𝔏 (𝔏 α))` | the monomials of positive degree |
| `pconst` | `.101001110110.` |  | `Poly → ℚ[i]` | the constant term |
| `isrealpoly` | `.101001110111.` |  | `Poly → 𝔹` | all coefficients real |
| `peq` | `.101011111100.` |  | `Poly → Poly → 𝔹` | the same polynomial |
| `fmvarp` | `.101011111101.` |  | `Poly → Poly` | the terms of positive degree |
| `fmisconst` | `.101011111110.` |  | `(𝔓 Poly ℕ) → 𝔹` | a row without a variable (the terms come in decreasing degree and a constant comes last) |
| `fmcheck` | `.101100000000.` |  | `(𝔓 Poly ℕ) → 𝔹` | does a row without a variable hold |
| `fmbad` | `.101100000001.` |  | `(𝔏 (𝔓 Poly ℕ))` | the rows that say 0 > 0 |
| `fmsame` | `.101100000011.` |  | `(𝔓 Poly ℕ) → (𝔓 Poly ℕ) → 𝔹` | the same terms of positive degree |
| `fmstronger` | `.101100000100.` |  | `(𝔓 Poly ℕ) → (𝔓 Poly ℕ) → 𝔹` | for two inequalities with the same terms of positive degree: the first implies the second |
| `fmsigns` | `.101100000110.` |  | `(𝔏 α) → (𝔏 (𝔓 Poly ℕ)) → ℕ` | the number of new rows when the monomial is eliminated |
| `fmispure` | `.101100000111.` |  | `(𝔏 α) → (𝔏 (𝔓 Poly ℕ)) → 𝔹` | the monomial has one sign in all rows |
| `fmdrop` | `.101100001000.` |  | `(𝔏 α) → (𝔏 (𝔓 Poly ℕ)) → (𝔏 (𝔓 Poly ℕ))` | the rows without the monomial |
| `fmbest` | `.101100001001.` |  | `(𝔏 (𝔏 α)) → (𝔏 (𝔓 Poly ℕ)) → (𝔏 α)` | the monomial with the fewest new rows |
| `fmcomb` | `.101001111110.` |  | `(𝔏 α) → (𝔓 Poly ℕ) → (𝔓 Poly ℕ) → (𝔓 Poly ℕ)` | p has a positive coefficient a for m, q a negative one b: (−b)·p + a·q has none; strict if one of the two is |
| `fmfm` | `.101100001010.` |  | `(𝔏 α) → (𝔏 (𝔓 Poly ℕ)) → (𝔏 (𝔓 Poly ℕ))` | eliminate the monomial: the rows without it, and each lower bound combined with each upper bound |
| `fmpick` | `.101100001011.` |  | `(𝔓 Poly ℕ) → (𝔏 (𝔓 Poly ℕ)) → (𝔏 α)` | the monomial of an equality that occurs in the fewest other rows |
| `fmelim` | `.101100001100.` |  | `(𝔓 Poly ℕ) → (𝔏 (𝔓 Poly ℕ)) → (𝔏 (𝔓 Poly ℕ))` | solve the equality for a monomial and put it into the other rows |
| `fmsubst` | `.101100001101.` |  | `ℕ → (𝔏 (𝔓 Poly ℕ)) → (𝔏 (𝔓 Poly ℕ))` | eliminate the equality at this index |
| `fmfeasible` | `.101001111000.` |  | `(𝔏 (𝔓 Poly ℕ)) → 𝔹` | can all the rows hold at the same time (over the ordered field of the rationals, each monomial a variable) |
| `fmsign` | `.101100010011.` |  | `(𝔓 Poly ℕ) → (𝔓 Poly ℕ)` | an equation with a positive first coefficient |
| `fmfeasibleb` | `.101100001110.` |  | `𝔹 → (𝔏 (𝔓 Poly ℕ)) → 𝔹` | with True: the variables are integers |
| `atomalts` | `.101001111111.` |  | `Term → 𝔹 → (𝔏 (𝔏 (𝔓 Poly ℕ)))` | the alternatives (each a list of constraints) that make the atom have the value; [] if it is not a relation |
| `fmprep` | `.101100011001.` |  | `Env → (𝔏 (𝔓 Poly ℕ)) → (𝔏 (𝔓 Poly ℕ))` | the rows with the facts about the variables (and, in the Kolmogorov theory, written with the probabilities of the minterms) |
| `issetatom` | `.101010001101.` |  | `Env → Term → 𝔹` | subset(S, T), or eq(S, T) with a Boolean expression on a side, or any eq if the sets are the only domain (no arithmetic) |
| `tomem` | `.101010001110.` |  | `Term → Term → Term` | the Boolean formula "element w is in the set S" |
| `bsetatom` | `.101010110011.` |  | `Env → Term → (𝔏 Term)` | the hook of the sets: a set atom that is decided by one element |
| `isrel` | `.101010000110.` |  | `Term → 𝔹` | a relation atom: eq, lt or le of two terms |

### Intuitionistic propositional logic by the contraction-free sequent calculus G4ip (Dyckhoff), a decision procedure (`lib/intuit.imo`)

| spec | bin | human | class | meaning |
|:--:|:--|:--|:--|:--|
| `ia` | `.101010011011.` |  | `Term → Term` | first argument |
| `ib` | `.101010011100.` |  | `Term → Term` | second argument |
| `iatom` | `.101010011110.` |  | `Term → 𝔹` | not a connective and not a constant |
| `inorm′` | `.101010100000.` |  | `ℕ → (𝔏 Term) → Term` | a connective applied to several arguments: nested to the right |

### Theories (axiomatic packages): records, activation with requirements and conflicts, and the simplifier (`lib/theory.imo`)

| spec | bin | human | class | meaning |
|:--:|:--|:--|:--|:--|
| `theorynames` | `.101001001110.` | `theorynames` | `(𝔏 𝕊)` | the names of all the theories |
| `thconflict` | `.101001010001.` |  | `𝕊 → 𝕊 → 𝔹` | do two theories exclude each other (either one says so) |
| `use` | `.101001010100.` | `use` | `𝕊 → Env → Env` | use name env: switch a theory on, with its requirements; every active theory that conflicts with it, and those that need one that goes, are switched off |
| `unuse` | `.101001010111.` | `unuse` | `𝕊 → Env → Env` | unuse name env: switch a theory off, and every active theory that requires it |
| `usetheories` | `.101001011000.` | `usetheories` | `(𝔏 𝕊) → Env → Env` | use, one after the other |
| `defaultenv` | `.101001011010.` | `defaultenv` | `Env` | the theories that are on by default |
| `envwith` | `.101001011011.` | `envwith` | `(𝔏 𝕊) → Env` | the default theories, then these (each may switch some off) |
| `activetheories` | `.101001011100.` | `activetheories` | `Env → (𝔏 𝕊)` | the names of the active theories, requirements first |
| `isactive` | `.101001011101.` | `isactive` | `𝕊 → Env → 𝔹` |  |
| `simplifyt` | `.101001011111.` | `simplifyt` | `Env → Term → Term` | the simplest form of a term under the active theories (rewriting, then Boolean canonical forms, until nothing changes) |
| `simpe` | `.101001100000.` | `simpe` | `Env → 𝕊 → 𝕊` | simpe env "text": the simplest form of a statement or an expression, as text (the text itself if it does not parse) |
| `simp` | `.101001100001.` | `simp` | `𝕊 → 𝕊` | the simplest form under the default theories |
| `holdsv` | `.101001100010.` | `holdsv` | `Env → 𝕊 → ℕ` | the verdict as a number: 1 true for all values, 0 false for all, 2 undetermined |
| `holdse` | `.101001100011.` | `holdse` | `Env → 𝕊 → 𝔹` | holdse env "statement": ⊤ if it is true for all values of its variables, ⊥ if for none, ⍰ if the theories cannot tell |
| `holds` | `.101001100100.` | `holds` | `𝕊 → 𝔹` | holds "statement": under the default theories |
| `axiomsof` | `.101001100101.` | `axiomsof` | `𝕊 → (𝔏 𝕊)` | the axioms of a theory, as text |
| `theoremsof` | `.101001100110.` | `theoremsof` | `𝕊 → (𝔏 𝕊)` | the theorems of a theory (each is checked by checktheory) |
| `describe` | `.101001100111.` | `describe` | `𝕊 → 𝕊` | a line about a theory |
| `checktheory` | `.101001101000.` | `checktheory` | `𝕊 → (𝔏 𝕊)` | the theorems of a theory that do not hold in an environment with the theory on (an empty list: all hold) |

### The registry of theories, their compiled forms, and the first packages: core (logic and equality), arith (commutative rings and (`lib/theories.imo`)

| spec | bin | human | class | meaning |
|:--:|:--|:--|:--|:--|
| `registry` | `.101001001101.` |  | `(𝔏 Theory)` | every theory of the library, in the order of definition |
| `compilesig` | `.101001101111.` |  | `𝕊 → Sig` | the operators of a theory and of its requirements, the theory itself last (it wins on a clash) |
| `envof` | `.101001010110.` |  | `(𝔏 𝕊) → Env` | the environment of a list of theory names (requirements first) |

### Logic modes and algebraic theories: classical and intuitionistic logic, groups, abelian groups, the algebra of sets, lattices (`lib/th_algebra.imo`)

| spec | bin | human | class | meaning |
|:--:|:--|:--|:--|:--|
| `latticehook` | `.101101001001.` |  | `Env → Term → (𝔏 Term)` | eq(a, b) with a lattice term on a side: true if the free lattice proves it |

### Foundations: ZFC (hereditarily finite sets, evaluated) and ETCS, Lawvere's elementary theory of the category of sets (morphisms, normalised) (`lib/th_found.imo`)

| spec | bin | human | class | meaning |
|:--:|:--|:--|:--|:--|
| `zknown` | `.101010111010.` |  | `Term → 𝔹` | a set whose elements are all ground |
| `zopair` | `.101011000101.` |  | `Term → Term → Term` | Kuratowski: (a, b) = {{a}, {a, b}} |
| `zeqhook` | `.101011000110.` |  | `Env → Term → (𝔏 Term)` | two different sets (or numbers) with known elements are different |
| `zmemhook` | `.101011001000.` |  | `Env → Term → (𝔏 Term)` | x ∈ {a, b, …} is x = a ∨ x = b ∨ … |
| `zsubhook` | `.101011001001.` |  | `Env → Term → (𝔏 Term)` | {a, b, …} ⊆ B is a ∈ B ∧ b ∈ B ∧ … |

### Kolmogorov's probability, decided exactly for any finite number of events (`lib/th_prob.imo`)

| spec | bin | human | class | meaning |
|:--:|:--|:--|:--|:--|
| `isconj` | `.101011001110.` |  | `Term → 𝔹` | an event, or a conjunction of events |
| `probof` | `.101011010000.` |  | `(𝔏 Term) → Term` | P of the intersection of a list of events (P of the empty intersection is 1) |
| `probsub` | `.101101011001.` |  | `(𝔏 Term) → Term → Poly` | the events that occur, an atom: P(∩J) as a sum over the minterms |
| `probmt` | `.101101011011.` |  | `(𝔏 Term) → (𝔏 (𝔓 Poly ℕ))` | the minterm probabilities are ≥ 0 and their sum is 1 |
| `probprep` | `.101100011010.` |  | `Env → (𝔏 (𝔓 Poly ℕ)) → (𝔏 (𝔓 Poly ℕ))` | rows over the probabilities of intersections, written over the probabilities of the minterms (up to five events) |

### The Gregorian calendar (`lib/calendar.imo`)

| spec | bin | human | class | meaning |
|:--:|:--|:--|:--|:--|
| `isleap` | `.101101111011.` | `isleap` | `ℤ → 𝔹` |  |
| `yearlen` | `.101101111100.` | `yearlen` | `ℤ → ℤ` |  |
| `monthlen` | `.101101111101.` | `monthlen` | `ℤ → ℤ → ℤ` |  |
| `daysbefore` | `.101101111110.` | `daysbefore` | `ℤ → ℤ → ℤ` |  |
| `isvalid` | `.101101111111.` | `isvalid` | `ℤ → ℤ → ℤ → 𝔹` |  |
| `dayofyear` | `.101110000000.` | `dayofyear` | `ℤ → ℤ → ℤ → ℤ` |  |
| `daynumber` | `.101110000001.` | `daynumber` | `ℤ → ℤ → ℤ → ℤ` |  |
| `fromdaynumber` | `.101110001000.` | `fromdaynumber` | `ℤ → (𝔓 ℤ (𝔓 ℤ ℤ))` |  |
| `weekday` | `.101110001001.` | `weekday` | `ℤ → ℤ` |  |
| `weekdayof` | `.101110001010.` | `weekdayof` | `ℤ → ℤ → ℤ → ℤ` |  |
| `datediff` | `.101110001011.` | `datediff` | `ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ` |  |
| `adddays` | `.101110010010.` | `adddays` | `ℤ → ℤ → ℤ → ℤ → (𝔓 ℤ (𝔓 ℤ ℤ))` |  |
| `isoyear` | `.101110010011.` | `isoyear` | `ℤ → ℤ` |  |
| `isoweek` | `.101110010100.` | `isoweek` | `ℤ → ℤ` |  |
| `easter` | `.101110011001.` | `easter` | `ℤ → (𝔓 ℤ ℤ)` |  |
| `monthname` | `.101110011010.` | `monthname` | `ℕ → 𝕊` |  |
| `dayname` | `.101110011011.` | `dayname` | `ℕ → 𝕊` |  |
| `isodate` | `.101110011100.` | `isodate` | `ℕ → ℕ → ℕ → 𝕊` |  |
| `parseisodate` | `.101110011110.` | `parseisodate` | `𝕊 → (𝔏 (𝔓 ℕ (𝔓 ℕ ℕ)))` |  |

### Graphs (`lib/graph.imo`)

| spec | bin | human | class | meaning |
|:--:|:--|:--|:--|:--|
| `digraph` | `.101110100010.` | `digraph` | `(𝔏 ℤ[i]) → (𝔏 (𝔓 ℤ[i] ℤ[i])) → (Dict (𝔏 ℤ[i]))` |  |
| `ugraph` | `.101110100100.` | `ugraph` | `(𝔏 ℤ[i]) → (𝔏 (𝔓 ℤ[i] ℤ[i])) → (Dict (𝔏 ℤ[i]))` |  |
| `neighbors` | `.101110100101.` | `neighbors` | `(Dict (𝔏 ℤ[i])) → ℤ[i] → (𝔏 ℤ[i])` |  |
| `vertices` | `.101110100110.` | `vertices` | `(Dict (𝔏 ℤ[i])) → (𝔏 ℤ[i])` |  |
| `degree` | `.101110100111.` | `degree` | `(Dict (𝔏 ℤ[i])) → ℤ[i] → ℕ` |  |
| `edges` | `.101110101000.` | `edges` | `(Dict (𝔏 ℤ[i])) → (𝔏 (𝔓 ℤ[i] ℤ[i]))` |  |
| `reversed` | `.101110101001.` | `reversed` | `(Dict (𝔏 ℤ[i])) → (Dict (𝔏 ℤ[i]))` |  |
| `bfs` | `.101110101110.` | `bfs` | `(Dict (𝔏 ℤ[i])) → ℤ[i] → (𝔏 ℤ[i])` |  |
| `dfs` | `.101110110001.` | `dfs` | `(Dict (𝔏 ℤ[i])) → ℤ[i] → (𝔏 ℤ[i])` |  |
| `reachable` | `.101110110010.` | `reachable` | `(Dict (𝔏 ℤ[i])) → ℤ[i] → ℤ[i] → 𝔹` |  |
| `components` | `.101110110100.` | `components` | `(Dict (𝔏 ℤ[i])) → (𝔏 (𝔏 ℤ[i]))` |  |
| `distances` | `.101110111000.` | `distances` | `(Dict (𝔏 ℤ[i])) → ℤ[i] → (Dict ℤ)` |  |
| `shortestpath` | `.101110111101.` | `shortestpath` | `(Dict (𝔏 ℤ[i])) → ℤ[i] → ℤ[i] → (𝔏 (𝔏 ℤ[i]))` |  |
| `toposort` | `.101111000000.` | `toposort` | `(Dict (𝔏 ℤ[i])) → (𝔏 ℤ[i])` |  |
| `isacyclic` | `.101111000001.` | `isacyclic` | `(Dict (𝔏 ℤ[i])) → 𝔹` |  |
| `isbipartite` | `.101111000100.` | `isbipartite` | `(Dict (𝔏 ℤ[i])) → 𝔹` |  |
| `isconnected` | `.101111000101.` | `isconnected` | `(Dict (𝔏 ℤ[i])) → 𝔹` |  |
| `wdigraph` | `.101111001000.` | `wdigraph` | `(𝔏 ℤ[i]) → (𝔏 (𝔓 ℤ[i] (𝔓 ℤ[i] ℚ))) → (Dict (𝔏 (𝔓 ℤ[i] ℚ)))` |  |
| `wugraph` | `.101111001001.` | `wugraph` | `(𝔏 ℤ[i]) → (𝔏 (𝔓 ℤ[i] (𝔓 ℤ[i] ℚ))) → (Dict (𝔏 (𝔓 ℤ[i] ℚ)))` |  |
| `dijkstra` | `.101111001110.` | `dijkstra` | `(Dict (𝔏 (𝔓 ℤ[i] ℚ))) → ℤ[i] → (Dict ℚ)` |  |
| `kruskal` | `.101111010001.` | `kruskal` | `(𝔏 (𝔓 ℤ[i] (𝔓 ℤ[i] ℚ))) → (𝔏 (𝔓 ℤ[i] (𝔓 ℤ[i] ℚ)))` |  |
| `mstweight` | `.101111010010.` | `mstweight` | `(𝔏 (𝔓 ℤ[i] (𝔓 ℤ[i] ℚ))) → ℚ` |  |

### Exact statistics on lists of rational numbers (`lib/stats.imo`)

| spec | bin | human | class | meaning |
|:--:|:--|:--|:--|:--|
| `total` | `.101111010100.` | `total` | `(𝔏 ℚ) → ℚ` |  |
| `average` | `.101111010101.` | `average` | `(𝔏 ℚ) → ℚ` |  |
| `spread` | `.101111010110.` | `spread` | `(𝔏 ℚ) → ℚ` |  |
| `median` | `.101111011000.` | `median` | `(𝔏 ℚ) → ℚ` |  |
| `modes` | `.101111011001.` | `modes` | `(𝔏 ℚ) → (𝔏 ℚ)` |  |
| `variance` | `.101111011010.` | `variance` | `(𝔏 ℚ) → ℚ` |  |
| `svariance` | `.101111011011.` | `svariance` | `(𝔏 ℚ) → ℚ` |  |
| `quantile` | `.101111011110.` | `quantile` | `ℚ → (𝔏 ℚ) → ℚ` |  |
| `iqr` | `.101111011111.` | `iqr` | `(𝔏 ℚ) → ℚ` |  |
| `covariance` | `.101111100000.` | `covariance` | `(𝔏 ℚ) → (𝔏 ℚ) → ℚ` |  |
| `correlation2` | `.101111100010.` | `correlation2` | `(𝔏 ℚ) → (𝔏 ℚ) → ℚ` |  |
| `linreg` | `.101111100011.` | `linreg` | `(𝔏 ℚ) → (𝔏 ℚ) → (𝔓 ℚ ℚ)` |  |
| `cumsum` | `.101111100100.` | `cumsum` | `(𝔏 ℚ) → (𝔏 ℚ)` |  |
| `movingavg` | `.101111100101.` | `movingavg` | `ℕ → (𝔏 ℚ) → (𝔏 ℚ)` |  |
| `weightedmean` | `.101111100110.` | `weightedmean` | `(𝔏 ℚ) → (𝔏 ℚ) → ℚ` |  |
| `ranks` | `.101111100111.` | `ranks` | `(𝔏 ℚ) → (𝔏 ℚ)` |  |

### Plane geometry with exact rational coordinates (`lib/geom.imo`)

| spec | bin | human | class | meaning |
|:--:|:--|:--|:--|:--|
| `ptx` | `.101111101001.` | `ptx` | `(𝔓 ℚ ℚ) → ℚ` |  |
| `pty` | `.101111101010.` | `pty` | `(𝔓 ℚ ℚ) → ℚ` |  |
| `vsub2` | `.101111101011.` | `vsub2` | `(𝔓 ℚ ℚ) → (𝔓 ℚ ℚ) → (𝔓 ℚ ℚ)` |  |
| `vadd2` | `.101111101100.` | `vadd2` | `(𝔓 ℚ ℚ) → (𝔓 ℚ ℚ) → (𝔓 ℚ ℚ)` |  |
| `vscale2` | `.101111101101.` | `vscale2` | `ℚ → (𝔓 ℚ ℚ) → (𝔓 ℚ ℚ)` |  |
| `dotp` | `.101111101110.` | `dotp` | `(𝔓 ℚ ℚ) → (𝔓 ℚ ℚ) → ℚ` |  |
| `crossp` | `.101111101111.` | `crossp` | `(𝔓 ℚ ℚ) → (𝔓 ℚ ℚ) → ℚ` |  |
| `dist2` | `.101111110000.` | `dist2` | `(𝔓 ℚ ℚ) → (𝔓 ℚ ℚ) → ℚ` |  |
| `cross3` | `.101111110001.` | `cross3` | `(𝔓 ℚ ℚ) → (𝔓 ℚ ℚ) → (𝔓 ℚ ℚ) → ℚ` |  |
| `orient` | `.101111110010.` | `orient` | `(𝔓 ℚ ℚ) → (𝔓 ℚ ℚ) → (𝔓 ℚ ℚ) → ℤ` |  |
| `triarea2` | `.101111110011.` | `triarea2` | `(𝔓 ℚ ℚ) → (𝔓 ℚ ℚ) → (𝔓 ℚ ℚ) → ℚ` |  |
| `iscollinear` | `.101111110100.` | `iscollinear` | `(𝔓 ℚ ℚ) → (𝔓 ℚ ℚ) → (𝔓 ℚ ℚ) → 𝔹` |  |
| `midpoint` | `.101111110101.` | `midpoint` | `(𝔓 ℚ ℚ) → (𝔓 ℚ ℚ) → (𝔓 ℚ ℚ)` |  |
| `centroid` | `.101111110110.` | `centroid` | `(𝔏 (𝔓 ℚ ℚ)) → (𝔓 ℚ ℚ)` |  |
| `bbox` | `.101111110111.` | `bbox` | `(𝔏 (𝔓 ℚ ℚ)) → (𝔓 (𝔓 ℚ ℚ) (𝔓 ℚ ℚ))` |  |
| `onsegment` | `.101111111000.` | `onsegment` | `(𝔓 ℚ ℚ) → (𝔓 ℚ ℚ) → (𝔓 ℚ ℚ) → 𝔹` |  |
| `segmentsintersect` | `.101111111001.` | `segmentsintersect` | `(𝔓 ℚ ℚ) → (𝔓 ℚ ℚ) → (𝔓 ℚ ℚ) → (𝔓 ℚ ℚ) → 𝔹` |  |
| `lineintersection` | `.101111111010.` | `lineintersection` | `(𝔓 ℚ ℚ) → (𝔓 ℚ ℚ) → (𝔓 ℚ ℚ) → (𝔓 ℚ ℚ) → (𝔏 (𝔓 ℚ ℚ))` |  |
| `circumcenter` | `.101111111011.` | `circumcenter` | `(𝔓 ℚ ℚ) → (𝔓 ℚ ℚ) → (𝔓 ℚ ℚ) → (𝔏 (𝔓 ℚ ℚ))` |  |
| `polyarea2` | `.101111111101.` | `polyarea2` | `(𝔏 (𝔓 ℚ ℚ)) → ℚ` |  |
| `polyarea` | `.101111111110.` | `polyarea` | `(𝔏 (𝔓 ℚ ℚ)) → ℚ` |  |
| `signedarea2` | `.101111111111.` | `signedarea2` | `(𝔏 (𝔓 ℚ ℚ)) → ℚ` |  |
| `polyperimeter2` | `.110000000000.` | `polyperimeter2` | `(𝔏 (𝔓 ℚ ℚ)) → (𝔏 ℚ)` |  |
| `inpolygon` | `.110000000011.` | `inpolygon` | `(𝔓 ℚ ℚ) → (𝔏 (𝔓 ℚ ℚ)) → ℤ` |  |
| `isconvex` | `.110000000100.` | `isconvex` | `(𝔏 (𝔓 ℚ ℚ)) → 𝔹` |  |
| `convexhull` | `.110000001001.` | `convexhull` | `(𝔏 (𝔓 ℚ ℚ)) → (𝔏 (𝔓 ℚ ℚ))` |  |
| `closestpair2` | `.110000001010.` | `closestpair2` | `(𝔏 (𝔓 ℚ ℚ)) → ℚ` |  |

### Regular expressions by Brzozowski derivatives (`lib/regex.imo`)

| spec | bin | human | class | meaning |
|:--:|:--|:--|:--|:--|
| `rxempty` | `.110000010000.` | `rxempty` | `Term` |  |
| `rxeps` | `.110000010001.` | `rxeps` | `Term` |  |
| `rxchar` | `.110000010010.` | `rxchar` | `𝕮 → Term` |  |
| `rxrange` | `.110000010011.` | `rxrange` | `𝕮 → 𝕮 → Term` |  |
| `rxclass` | `.110000010101.` | `rxclass` | `ℕ → (𝔏 Term) → Term` |  |
| `rxany` | `.110000010111.` | `rxany` | `Term` |  |
| `rxcat` | `.110000011000.` | `rxcat` | `Term → Term → Term` |  |
| `rxalt` | `.110000011001.` | `rxalt` | `Term → Term → Term` |  |
| `rxstar` | `.110000011010.` | `rxstar` | `Term → Term` |  |
| `rxnullable` | `.110000011011.` | `rxnullable` | `Term → 𝔹` |  |
| `rxderiv` | `.110000011110.` | `rxderiv` | `𝕮 → Term → Term` |  |
| `rxderivs` | `.110000011111.` | `rxderivs` | `𝕊 → Term → Term` |  |
| `rxmatches` | `.110000100000.` | `rxmatches` | `Term → 𝕊 → 𝔹` |  |
| `rxparse` | `.110000101111.` | `rxparse` | `𝕊 → Term` |  |
| `rxfull` | `.110000110000.` | `rxfull` | `𝕊 → 𝕊 → 𝔹` |  |
| `rxprefix` | `.110000110100.` | `rxprefix` | `𝕊 → 𝕊 → (𝔏 ℕ)` |  |
| `rxsearch` | `.110000110110.` | `rxsearch` | `𝕊 → 𝕊 → (𝔏 (𝔓 ℕ ℕ))` |  |
| `rxfindall` | `.110000111000.` | `rxfindall` | `𝕊 → 𝕊 → (𝔏 𝕊)` |  |
| `rxreplace` | `.110000111010.` | `rxreplace` | `𝕊 → 𝕊 → 𝕊 → 𝕊` |  |
| `rxsplit` | `.110000111100.` | `rxsplit` | `𝕊 → 𝕊 → (𝔏 𝕊)` |  |

### Encodings and checksums (`lib/encode.imo`)

| spec | bin | human | class | meaning |
|:--:|:--|:--|:--|:--|
| `binand` | `.110000111110.` | `binand` | `ℕ → ℕ → ℕ` |  |
| `binor` | `.110000111111.` | `binor` | `ℕ → ℕ → ℕ` |  |
| `binxor` | `.110001000000.` | `binxor` | `ℕ → ℕ → ℕ` |  |
| `binshl` | `.110001000001.` | `binshl` | `ℕ → ℕ → ℕ` |  |
| `binshr` | `.110001000010.` | `binshr` | `ℕ → ℕ → ℕ` |  |
| `graycode` | `.110001000011.` | `graycode` | `ℕ → ℕ` |  |
| `fromgray` | `.110001000100.` | `fromgray` | `ℕ → ℕ` |  |
| `utf8bytes` | `.110001000110.` | `utf8bytes` | `𝕊 → (𝔏 ℕ)` |  |
| `utf8string` | `.110001001101.` | `utf8string` | `(𝔏 ℕ) → (𝔏 𝕊)` |  |
| `hexencode` | `.110001001111.` | `hexencode` | `(𝔏 ℕ) → 𝕊` |  |
| `hexdecode` | `.110001010001.` | `hexdecode` | `𝕊 → (𝔏 (𝔏 ℕ))` |  |
| `base64encode` | `.110001010100.` | `base64encode` | `(𝔏 ℕ) → 𝕊` |  |
| `base64decode` | `.110001011001.` | `base64decode` | `𝕊 → (𝔏 (𝔏 ℕ))` |  |
| `percentencode` | `.110001011100.` | `percentencode` | `𝕊 → 𝕊` |  |
| `percentdecode` | `.110001011110.` | `percentdecode` | `𝕊 → (𝔏 𝕊)` |  |
| `adler32` | `.110001100000.` | `adler32` | `(𝔏 ℕ) → ℕ` |  |
| `crc32` | `.110001100111.` | `crc32` | `(𝔏 ℕ) → ℕ` |  |
| `luhncheck` | `.110001101011.` | `luhncheck` | `𝕊 → 𝔹` |  |
| `luhndigit` | `.110001101100.` | `luhndigit` | `𝕊 → ℕ` |  |
| `numwords` | `.110001110011.` | `numwords` | `ℕ → 𝕊` |  |
| `vigenere` | `.110001111011.` | `vigenere` | `𝕊 → 𝕊 → 𝕊` |  |
| `unvigenere` | `.110001111100.` | `unvigenere` | `𝕊 → 𝕊 → 𝕊` |  |

### Pseudo-random numbers as pure functions of an explicit state, low-discrepancy sequences, and hash functions (`lib/prng.imo`)

| spec | bin | human | class | meaning |
|:--:|:--|:--|:--|:--|
| `minstd` | `.110001111101.` | `minstd` | `ℕ → ℕ` |  |
| `lcgansi` | `.110001111110.` | `lcgansi` | `ℕ → ℕ` |  |
| `lcgmmix` | `.110001111111.` | `lcgmmix` | `ℕ → ℕ` |  |
| `xorshift32` | `.110010001000.` | `xorshift32` | `ℕ → ℕ` |  |
| `xorshift64` | `.110010001001.` | `xorshift64` | `ℕ → ℕ` |  |
| `prngstream` | `.110010001100.` | `prngstream` | `(ℕ → ℕ) → ℕ → ℕ → (𝔏 ℕ)` |  |
| `prngbelow` | `.110010001110.` | `prngbelow` | `(ℕ → ℕ) → ℕ → ℕ → ℕ → (𝔏 ℕ)` |  |
| `shuffle` | `.110010010001.` | `shuffle` | `(ℕ → ℕ) → ℕ → (𝔏 α) → (𝔏 α)` |  |
| `sample` | `.110010010010.` | `sample` | `(ℕ → ℕ) → ℕ → ℕ → (𝔏 α) → (𝔏 α)` |  |
| `choice` | `.110010010011.` | `choice` | `(ℕ → ℕ) → ℕ → (𝔏 α) → (𝔏 α)` |  |
| `vandercorput` | `.110010010100.` | `vandercorput` | `ℕ → ℕ → ℚ` |  |
| `halton` | `.110010010101.` | `halton` | `ℕ → (𝔓 ℚ ℚ)` |  |
| `fnvhash32` | `.110010010110.` | `fnvhash32` | `(𝔏 ℕ) → ℕ` |  |
| `fnvhash64` | `.110010010111.` | `fnvhash64` | `(𝔏 ℕ) → ℕ` |  |
| `djbhash` | `.110010011000.` | `djbhash` | `(𝔏 ℕ) → ℕ` |  |

### Enumerative combinatorics: triangles of numbers, lists of combinatorial objects, permutations as numbers (`lib/combin.imo`)

| spec | bin | human | class | meaning |
|:--:|:--|:--|:--|:--|
| `pascalrow` | `.110010011110.` | `pascalrow` | `ℕ → (𝔏 ℕ)` |  |
| `pascaltriangle` | `.110010100000.` | `pascaltriangle` | `ℕ → (𝔏 (𝔏 ℕ))` |  |
| `multinomial` | `.110010100001.` | `multinomial` | `(𝔏 ℕ) → ℕ` |  |
| `multichoose` | `.110010100011.` | `multichoose` | `ℕ → ℕ → ℕ` |  |
| `fallingfactorial` | `.110010100100.` | `fallingfactorial` | `ℕ → ℕ → ℕ` |  |
| `risingfactorial` | `.110010100101.` | `risingfactorial` | `ℕ → ℕ → ℕ` |  |
| `derangements` | `.110010100110.` | `derangements` | `ℕ → ℕ` |  |
| `rencontres` | `.110010100111.` | `rencontres` | `ℕ → ℕ → ℕ` |  |
| `eulerianrow` | `.110010101010.` | `eulerianrow` | `ℕ → (𝔏 ℕ)` |  |
| `eulerian` | `.110010101011.` | `eulerian` | `ℕ → ℕ → ℕ` |  |
| `narayana` | `.110010101100.` | `narayana` | `ℕ → ℕ → ℕ` |  |
| `motzkin` | `.110010101101.` | `motzkin` | `ℕ → ℕ` |  |
| `schroeder` | `.110010101110.` | `schroeder` | `ℕ → ℕ` |  |
| `compositions` | `.110010101111.` | `compositions` | `ℕ → (𝔏 (𝔏 ℕ))` |  |
| `partitionlist` | `.110010110001.` | `partitionlist` | `ℕ → (𝔏 (𝔏 ℕ))` |  |
| `dyckpaths` | `.110010110011.` | `dyckpaths` | `ℕ → (𝔏 𝕊)` |  |
| `lyndonwords` | `.110010110111.` | `lyndonwords` | `ℕ → ℕ → (𝔏 (𝔏 ℕ))` |  |
| `lehmer` | `.110010111000.` | `lehmer` | `(𝔏 ℕ) → (𝔏 ℕ)` |  |
| `unlehmer` | `.110010111101.` | `unlehmer` | `(𝔏 ℕ) → (𝔏 ℕ)` |  |
| `permrank` | `.110010111111.` | `permrank` | `(𝔏 ℕ) → ℕ` |  |
| `permunrank` | `.110011000001.` | `permunrank` | `ℕ → ℕ → (𝔏 (𝔏 ℕ))` |  |
| `nextperm` | `.110011000010.` | `nextperm` | `(𝔏 ℕ) → (𝔏 (𝔏 ℕ))` |  |
| `inversions` | `.110011000011.` | `inversions` | `(𝔏 ℕ) → ℕ` |  |
| `descents` | `.110011000100.` | `descents` | `(𝔏 ℕ) → ℕ` |  |
| `permsign` | `.110011000101.` | `permsign` | `(𝔏 ℕ) → ℤ` |  |
| `setpartitions` | `.110011001000.` | `setpartitions` | `(𝔏 α) → (𝔏 (𝔏 (𝔏 α)))` |  |

### Formal names, the two bodies a declaration may have, and the raw codes (`lib/param.imo`)

| spec | bin | human | class | meaning |
|:--:|:--|:--|:--|:--|
| `sym` | `.110011110111.` | `sym` | `𝕊 → Param` | the formal name a string spells; x in D := sym "x" declares the free parameter x |
| `=param` | `.110011111000.` | `==` | `Param → Param → 𝔹` | two formal names are the same |
| `unknown` | `.110011111001.` | `unknown` | `𝕊 → α` | a placeholder: demanding it ends the run with "x unknown" |

### Definition sets (`lib/sets.imo`)

| spec | bin | human | class | meaning |
|:--:|:--|:--|:--|:--|
| `setb` | `.110100001100.` | `setb` | `α → Ω → (Cls α)` | {x in D \| φ}: the elements x of D at which φ is true |
| `enum` | `.110100001101.` | `enum` | `(𝔏 α) → (Cls α)` | {a, b, …}: the elements of the list |
| `enumᴿ` | `.110100001110.` |  | `(𝔏 α) → (Cls α)` | the same over ℝ or ℝ[i], where the elements are compared by ≐ᴿ |
| `∈ᶜ` | `.110100001111.` | `member` | `α → (Cls α) → Ω` | α is an element of S (a statement) |
| `∪ᶜ` | `.110100010000.` | `union` | `(Cls α) → (Cls α) → (Cls α)` | union |
| `∩ᶜ` | `.110100010001.` | `inter` | `(Cls α) → (Cls α) → (Cls α)` | intersection |
| `∖ᶜ` | `.110100010010.` | `setminus` | `(Cls α) → (Cls α) → (Cls α)` | the elements of the first set that are not in the second |
| `∁ᶜ` | `.110100010011.` | `compl` | `(Cls α) → (Cls α)` | the elements of the class that are not in the set |

### Codes and the reference algorithms on them (`lib/code.imo`)

| spec | bin | human | class | meaning |
|:--:|:--|:--|:--|:--|
| `nfᵏ` | `.110100110010.` |  | `𝔇 → 𝔇` | the code of a digit string: the leading zeros dropped |
| `ndᵏ` | `.110100110011.` |  | `𝔹 → 𝔇 → 𝔇` | the code τδ (append the last digit δ) |
| `sucᵏ` | `.110100110110.` |  | `𝔇 → 𝔇` | the shortlex successor: the binary increment |
| `preᵏ` | `.110100110111.` |  | `𝔇 → 𝔇` | the shortlex predecessor of a code that is not 0 |
| `cmpᵏ` | `.110100111000.` |  | `𝔇 → 𝔇 → 𝔒` | the shortlex comparison of two codes |
| `lnᵏ` | `.110100111011.` |  | `(𝔏 α) → 𝔇` | the length of a list as a binary number |
| `adᵏ` | `.110100111100.` |  | `𝔇 → 𝔇 → 𝔹 → 𝔇` | binary addition with a carry |
| `sbᵏ` | `.110100111101.` |  | `𝔇 → 𝔇 → 𝔹 → 𝔇` | binary subtraction with a borrow, of a number that is not greater |
| `dvᵏ` | `.110100111110.` |  | `𝔇 → 𝔇 → (𝔓 𝔇 𝔇)` | binary long division by η ≠ 0: (quotient, remainder) |
| `blᵏ` | `.110101000100.` |  | `𝔇 → 𝔇` | the digits of pf(w), least significant first:  w, then β, then 0, then the ones |
| `ibᵏ` | `.110101000101.` |  | `𝔇 → 𝔇` | a list without its last element |
| `jnᵏ` | `.110101000110.` |  | `(𝔏 𝔇) → 𝔇` | the concatenation pf(w₁) … pf(wₙ), the code of the finite list; 0 for the empty list |
| `unᵏ` | `.110101001011.` |  | `𝔇 → (𝔏 𝔹) → (𝔓 𝔹 (𝔏 𝔇))` | the leading ones, counted by κ; then the digits β, which give ℓ + 1 |
| `ctᵏ` | `.110101001110.` |  | `𝔇 → (𝔏 𝔹)` | a list with as many elements as the binary number says, made as far as it is read |
| `wdᵏ` | `.110101001101.` |  | `(𝔏 𝔹) → 𝔇 → (𝔓 𝔹 (𝔏 𝔇))` | the word of the length of κ: one digit, or a word that begins with 1 |
| `psᵏ` | `.110101010001.` |  | `𝔇 → (𝔏 𝔇)` | the blocks of a concatenation, and the empty list for any other code (Pred_S) |
| `⊞ᵏ` | `.110101111001.` |  | `𝔇 → 𝔇 → 𝔇` | serial addition (Theorem 4.4) |
| `⊠ᵏ` | `.110101111100.` |  | `𝔇 → 𝔇 → 𝔇` | shift-and-add (Definition 4.6): the digits of the second operand are scanned |
| `∗ᵏ` | `.110101111110.` |  | `𝔇 → 𝔇` | the conjugate: z̄ = z₀ + z̄′·(−1 − i), z′ the code without its last digit |
| `𝒩ᵏ` | `.110101111111.` |  | `𝔇 → 𝔇` | the norm z·z̄ |
| `ℜᵏ` | `.110110000000.` |  | `𝔇 → 𝔇` | the code of the real part (Theorem 4.11) |
| `ebᵏ` | `.110110000111.` |  | `𝔹 → 𝔹 → 𝔇 → 𝔇` | the block (h, h, 0, l) in front of the blocks ρ of higher weight |
| `tqᵏ` | `.110110001011.` |  | `𝔹 → 𝔹 → 𝔹 → 𝔹 → 𝔇 → 𝔇` | the two binary digits of the positive part (σ = ⊤) or of the negative part of r = d₀ − d₁ + 2d₃ |
| `sgᵏ` | `.110110001100.` |  | `(𝔓 𝔒 𝔇) → 𝔇` | the code of an integer given by its sign and its absolute value in binary |
| `utᵏ` | `.110110010000.` |  | `𝔇 → 𝔇` | the unit u for which u·z lies in the quadrant |
| `code` | `.110010111011.` | `code` | `𝕊 → Code` | the code written by a string of the digits 1 and 0, most significant first (leading zeros are dropped) |
| `code_text` | `.110110011000.` | `code_text` | `Code → 𝕊` | the digits of a code as text: the inverse of code |
| `code_val` | `.110110011001.` | `code_val` | `Code → ℤ[i]` | the Gaussian integer of a code (Theorem 2.2): Σ dₖ (i − 1)ᵏ |
| `code_of` | `.110110011010.` | `code_of` | `ℤ[i] → Code` | the code of a Gaussian integer: the inverse of val |
| `code_pos` | `.110110011011.` | `code_pos` | `Code → ℕ` | the position of a code in the shortlex order (Proposition 2.3): Σ dₖ 2ᵏ |
| `code_at` | `.110110011100.` | `code_at` | `ℕ → Code` | the code at a position: the inverse of pos |
| `code_len` | `.110110011101.` | `code_len` | `Code → ℕ` | the number of digits of a code (the code 0 has one) |
| `code_next` | `.110110011110.` | `code_next` | `Code → Code` | the next code in the shortlex order |
| `code_cmp` | `.110110011111.` | `code_cmp` | `Code → Code → 𝔒` | the shortlex comparison of two codes |
| `code_lt` | `.110110100000.` | `code_lt` | `Code → Code → 𝔹` | does the first code stand before the second one in the shortlex order? |
| `code_eq` | `.110110100001.` | `code_eq` | `Code → Code → 𝔹` | are two codes the same string? |
| `code_pair` | `.110110100010.` | `code_pair` | `Code → Code → Code` | the positional pair ⟨x, y⟩ (Definition 2.5): the digits of x at the even positions, those of y at the odd ones |
| `code_fst` | `.110110100011.` | `code_fst` | `Code → Code` | the first component of a positional pair: the even positions |
| `code_snd` | `.110110100100.` | `code_snd` | `Code → Code` | the second component of a positional pair: the odd positions |
| `code_block` | `.110110100101.` | `code_block` | `Code → Code` | the self-delimiting block pf(w) = u(|w|) w of a code (Definition 2.8) |
| `code_join` | `.110110100110.` | `code_join` | `(𝔏 Code) → Code` | the concatenation pf(w₁) … pf(wₙ) of blocks; 0 for the empty list |
| `code_is_join` | `.110110100111.` | `code_is_join` | `Code → 𝔹` | is the code 0 or a concatenation of blocks? |
| `code_split` | `.110110101000.` | `code_split` | `Code → (𝔏 Code)` | the words of a concatenation of blocks, and the empty list for any other code (Pred_S) |
| `code_add` | `.110110101001.` | `code_add` | `Code → Code → Code` | the serial adder (Theorem 4.4): 15 carries |
| `code_sub` | `.110110101010.` | `code_sub` | `Code → Code → Code` | the serial subtractor: 15 carries |
| `code_neg` | `.110110101011.` | `code_neg` | `Code → Code` | serial negation: 5 carries |
| `code_mul` | `.110110101100.` | `code_mul` | `Code → Code → Code` | shift-and-add (Definition 4.6) |
| `code_conj` | `.110110101101.` | `code_conj` | `Code → Code` | the code of the conjugate (Theorem 4.7) |
| `code_norm` | `.110110101110.` | `code_norm` | `Code → Code` | the code of the norm z·z̄ |
| `code_re` | `.110110101111.` | `code_re` | `Code → Code` | the code of the real part, by the block machine of Theorem 4.11 |
| `code_im` | `.110110110000.` | `code_im` | `Code → Code` | the code of the imaginary part, by the block machine |
| `code_real` | `.110110110001.` | `code_real` | `Code → 𝔹` | does the code lie on the real axis?  (every block is 0000, 0001, 1100 or 1101: Theorem 4.9) |
| `code_natural` | `.110110110010.` | `code_natural` | `Code → 𝔹` | is it the code of a natural number?  (real, and 0 or an odd number of blocks: Corollary 4.15) |
| `code_sign` | `.110110110011.` | `code_sign` | `Code → 𝔒` | the sign of the real part, read from the blocks in one pass (Theorem 4.14) |
| `code_quo` | `.110110110100.` | `code_quo` | `Code → Code → Code` | the quotient of the centred Euclidean division (Definition 4.16); quo(z, 0) = 0 |
| `code_rem` | `.110110110101.` | `code_rem` | `Code → Code → Code` | the remainder: z = q·w + r with r/w in [−1/2, 1/2)²; rem(z, 0) = z |
| `code_assoc` | `.110110110110.` | `code_assoc` | `Code → Code` | the associate in the quadrant Re > 0, Im ≥ 0 (0 for 0) |
| `code_gcd` | `.110110110111.` | `code_gcd` | `Code → Code → Code` | the greatest common divisor in that quadrant, by Euclid's algorithm (Theorem 4.20) |
| `code_egcd` | `.110110111000.` | `code_egcd` | `Code → Code → (𝔏 Code)` | [g, u, v] with u·z + v·w = g = gcd(z, w) |
| `code_and` | `.110110111001.` | `code_and` | `Code → Code → Code` | the conjunction of the digits: the intersection of two sets of positions (Proposition 4.22) |
| `code_or` | `.110110111010.` | `code_or` | `Code → Code → Code` | the disjunction of the digits: the union |
| `code_xor` | `.110110111011.` | `code_xor` | `Code → Code → Code` | the exclusive or of the digits: the symmetric difference |
| `code_minus` | `.110110111100.` | `code_minus` | `Code → Code → Code` | the digits of x and not y: the difference |
| `code_pred_digit` | `.110110111101.` | `code_pred_digit` | `Code → (𝔏 Code)` | digit recursion: the code without its last digit (Proposition 5.5(a)) |
| `code_pred_pair` | `.110110111110.` | `code_pred_pair` | `Code → (𝔏 Code)` | pair recursion: the two components of a code at a position ≥ 2 |
| `code_pred_all` | `.110110111111.` | `code_pred_all` | `Code → (𝔏 Code)` | position recursion: every code of smaller position, in increasing order |
| `code_pred_blocks` | `.110111000000.` | `code_pred_blocks` | `Code → (𝔏 Code)` | sparse-membership recursion: the words of a concatenation of blocks |
| `code_pred_bits` | `.110111000001.` | `code_pred_bits` | `Code → (𝔏 Code)` | dense-membership recursion: the codes at the positions of the digits 1 |

### Verdicts, guards and search guards (`lib/verdict.imo`)

| spec | bin | human | class | meaning |
|:--:|:--|:--|:--|:--|
| `𝐔` | `.110111000101.` | `undetermined` | `Verdict` |  |
| `vd` | `.110111000110.` | `vd` | `𝔹 → Verdict` | a Boolean is a decided verdict (the embedding of {𝐓, 𝐅}) |
| `asⱽ` | `.110111000111.` |  | `Verdict → Verdict` | a truth value as a verdict (the checker writes it around the condition of a set) |
| `¬ⱽ` | `.110111001000.` | `not (prefix)` | `Verdict → Verdict` |  |
| `∧ⱽ` | `.110111001001.` | `and` | `Verdict → Verdict → Verdict` | Kleene's conjunction: the second operand is not asked when the first one is 𝐅 |
| `∨ⱽ` | `.110111001010.` | `or` | `Verdict → Verdict → Verdict` |  |
| `⇒ⱽ` | `.110111001011.` | `implies` | `Verdict → Verdict → Verdict` |  |
| `⇔ⱽ` | `.110111001100.` | `iff` | `Verdict → Verdict → Verdict` |  |
| `all_verdicts` | `.110111001101.` | `all_verdicts` | `(𝔏 Verdict) → Verdict` | the conjunction of a list of verdicts, its infimum in the truth order |
| `any_verdicts` | `.110111001110.` | `any_verdicts` | `(𝔏 Verdict) → Verdict` | the disjunction of a list of verdicts, its supremum |
| `verdict_true` | `.110111001111.` | `verdict_true` | `Verdict → 𝔹` | is the verdict true? |
| `verdict_false` | `.110111010000.` | `verdict_false` | `Verdict → 𝔹` | is the verdict false? |
| `verdict_decided` | `.110111010001.` | `verdict_decided` | `Verdict → 𝔹` | is the verdict true or false? |
| `verdict_below` | `.110111010010.` | `verdict_below` | `Verdict → Verdict → 𝔹` | the information order: undetermined is below every verdict, a decided one only below itself |
| `verdict_leq` | `.110111010011.` | `verdict_leq` | `Verdict → Verdict → 𝔹` | the truth order: false, undetermined, true |
| `cdⱽ` | `.110111010100.` | `verdict_code` | `Verdict → 𝔇` |  |
| `errᴷ` | `.110111010111.` |  | `𝕊 → α` | the failure; it ends the run with this reason |
| `undefᴷ` | `.110111011000.` |  | `α` | the undefined value ⊥: no value, no failure |
| `unsureᴷ` | `.110111011001.` |  | `α → α` | the value with the certified bit U |
| `resetᴷ` | `.110111011010.` |  | `𝔇 → 𝔇` | the code with the bit T |
| `assertᴷ` | `.110111011011.` |  | `𝔇 → 𝔇` | the code if its bit is T; a failure if the bit is U or there is no value |
| `⋔ⱽ` | `.110111011100.` | `if` | `Verdict → α → α → α` | the conditional on a verdict: an undetermined condition chooses nothing (the rule (wrong) of docs/spec §10.1) |
| `⋔Ω` | `.1000101110000.` | `if` | `Ω → α → α → α` | … on a statement about parameters: a term of the statement around it |
| `≐ᴮ` | `.1000101110001.` | `==` | `𝔹 → 𝔹 → 𝔹` | the equality of truth values |
| `≠ᴮ` | `.1000101110010.` | `/=` | `𝔹 → 𝔹 → 𝔹` |  |
| `guard` | `.110111011110.` | `guard` | `(ℕ → α → Verdict) → ℕ → (Guard α)` | the guard of a monotone family of verdicts, with the budget it is asked at |
| `guard_at` | `.110111011111.` | `guard_at` | `(Guard α) → ℕ → α → Verdict` | the verdict of a guard at a budget |
| `guard_ask` | `.110111100000.` | `guard_ask` | `(Guard α) → α → Verdict` | the verdict of a guard at its stored budget |
| `guard_budget` | `.110111100001.` | `guard_budget` | `(Guard α) → ℕ` | the stored budget |
| `guard_within` | `.110111100010.` | `guard_within` | `(Guard α) → ℕ → (Guard α)` | the same guard with another stored budget |
| `guard_strict` | `.110111100011.` | `guard_strict` | `(α → 𝔹) → (Guard α)` | a strict guard: true or false, at every budget |
| `guard_open` | `.110111100100.` | `guard_open` | `(α → 𝔹) → (Guard α)` | an open guard: true, or undetermined |
| `guard_refutable` | `.110111100101.` | `guard_refutable` | `(α → 𝔹) → (Guard α)` | a refutable guard: false when the test fails, else undetermined |
| `guard_cases` | `.110111100110.` | `guard_cases` | `(𝔏 (𝔓 (α → 𝔹) 𝔹)) → Verdict → (Guard α)` | a case list (Definition 3.7): the verdict of the first pattern that holds, else the default false or undetermined |
| `guard_and` | `.110111101000.` | `guard_and` | `(Guard α) → (Guard α) → (Guard α)` | the pointwise conjunction, asked at the greater of the two budgets |
| `guard_or` | `.110111101001.` | `guard_or` | `(Guard α) → (Guard α) → (Guard α)` | the pointwise disjunction |
| `guard_not` | `.110111101010.` | `guard_not` | `(Guard α) → (Guard α)` | the dual guard: strict stays strict, open and refutable are exchanged (Proposition 3.5) |
| `no_modulus` | `.110111101100.` | `no_modulus` | `Modulus` | no bound is known (∞) |
| `modulus` | `.110111101101.` | `modulus` | `ℕ → Modulus` | the members have positions at most this number |
| `bdⱽ` | `.110111101110.` |  | `Modulus → 𝔇 → 𝔹` | is the modulus at most the budget β (binary)? |
| `scⱽ` | `.110111110000.` |  | `(𝔇 → Verdict) → 𝔇 → 𝔇 → 𝔹 → Verdict` | κ the code to be tried, ω: were all verdicts so far 𝐅? |
| `bnⱽ` | `.110111110010.` |  | `ℕ → 𝔇` | a natural number in binary |

### Representation classes and their functors (`lib/class.imo`)

| spec | bin | human | class | meaning |
|:--:|:--|:--|:--|:--|
| `cl` | `.101100001.` | `cl` | `𝕊 → (𝔇 → 𝔹) → (α → 𝔇) → (𝔇 → α) → (𝔇 → α → α → Verdict) → (𝔹 → α → 𝕊) → 𝔹 → Verdict → (𝔎 α)` |  |
| `nmᴷ` | `.110111110110.` |  | `(𝔎 α) → 𝕊` | the name of the class in the human notation |
| `rgᴷ` | `.110111110111.` |  | `(𝔎 α) → 𝔇 → 𝔹` | the representation set |
| `eqᴷ` | `.110111111010.` |  | `(𝔎 α) → 𝔇 → α → α → Verdict` | the verdict equality at a budget |
| `prᴷ` | `.110111111011.` |  | `(𝔎 α) → 𝔹 → α → 𝕊` | the printer: ⊤ the human notation, ⊥ the spec notation |
| `juᴷ` | `.111000000000.` |  | `𝕊 → (𝔏 𝕊) → 𝕊` | the texts with a separator between them |
| `dgᴷ` | `.111000000001.` |  | `𝔇 → 𝕊` | the digits of a code |
| `lsᴷ` | `.111000000010.` |  | `𝔹 → (𝔏 𝕊) → 𝕊` | a list of spelled values |
| `pnᴷ` | `.111000000011.` |  | `(ℚ[i] → 𝕊) → 𝔹 → ℚ[i] → 𝕊` | a number: decimal in the human notation, a numeral of base i − 1 or a quotient of two in the spec notation |
| `numᴷ` | `.1000111011100.` |  | `ℚ[i] → ℚ[i]` | the number itself; a pair with the denominator 0 is none |
| `esᴷ` | `.111000000100.` |  | `𝕮 → 𝕮 → 𝕊` | a character inside a literal with the quotation mark χ; a surrogate is written \u{D800} |
| `hxᴷ` | `.111000000110.` |  | `𝔇 → 𝕊 → 𝕊` | a binary number in base sixteen |
| `nqᴷ` | `.111000010001.` |  | `𝔇 → 𝔇 → 𝔇` | the code ⟨P, D⟩ of the quotient ξ/η, η ≠ 0 (Proposition 11.8) |
| `chᴷ` | `.111000011100.` |  | `𝕮 → 𝔇` | the digit of a character, in binary; the empty character '' (the number B) has none, 0 |
| `seᴷ′` | `.111000011111.` |  | `𝕊 → 𝔇 → 𝔇` | α·B + d(c), with α·B = (α·16 + α)·2¹⁶ |
| `shᴷ` | `.111000100000.` |  | `𝔇 → 𝔇` | a binary number times 16 |
| `paramᴷ` | `.111000100101.` |  | `(𝔎 Param)` | formal names: the codes of strings, printed as the identifier (Definition 13.1) |
| `pairᴷ` | `.111000101000.` |  | `(𝔎 α) → (𝔎 β) → (𝔎 (𝔓 α β))` | C × D: the positional pair ⟨x, y⟩ |
| `inl` | `.111000101010.` | `inl` | `α → (Sum α β)` | a value of the first class of a sum |
| `inr` | `.111000101011.` | `inr` | `β → (Sum α β)` | a value of the second class of a sum |
| `either` | `.111000101100.` | `either` | `(α → γ) → (β → γ) → (Sum α β) → γ` | take a value of a sum apart |
| `sumᴷ` | `.111000101101.` |  | `(𝔎 α) → (𝔎 β) → (𝔎 (Sum α β))` | C + D: ⟨0, x⟩ or ⟨1, y⟩ |
| `fnᴷ` | `.111000101110.` |  | `𝔹 → 𝕊 → 𝕊 → 𝕊` | a function applied to one spelled argument |
| `listᴷ` | `.111000101111.` |  | `(𝔎 α) → (𝔎 (𝔏 α))` | finite sequences: the concatenation of the blocks of the elements |
| `leᴷ` | `.111000110000.` |  | `(𝔎 α) → 𝔇 → (𝔏 α) → (𝔏 α) → Verdict` | different lengths are 𝐅; otherwise the conjunction over the places |
| `⁇` | `.111000110010.` | `? (prefix)` | `(𝔎 α) → α → 𝟏` | ? e: the code of a value, its class forgotten; what the guards of its history certified is kept |
| `⁉` | `.111000110011.` | `!? (prefix)` | `(𝔎 α) → α → 𝟏` | !? e: the same code with a certified bit of its own: the history is forgotten too |
| `‼` | `.111000110100.` | `! (prefix)` | `(𝔎 α) → α → α` | ! e: the value itself if it is certified; a failure if it is not, or if there is none |
| `castᴷ` | `.111000110101.` |  | `(𝔎 α) → 𝟏 → α` | a free value read through a class: its code is refused when it is not in the representation set |
| `code_of_value` | `.111000110110.` | `code_of_value` | `(𝔎 α) → α → Code` | the code of a value, as a raw code |
| `is_code_in` | `.111000110111.` | `is_code_in` | `(𝔎 α) → Code → α → 𝔹` | is the code in the representation set of the class of the second argument (whose value is not used)? |
| `⩶` | `.111000111000.` | `!=` | `(𝔎 α) → α → α → 𝔹` | raw identity (!=): do two values have the same code?  (Definition 12.1) |
| `≠ʳ` | `.111000111001.` | `/!=` | `(𝔎 α) → α → α → 𝔹` | the negation of raw identity (/!=) |
| `≐ⱽ` | `.111000111010.` | `==` | `(𝔎 α) → α → α → Verdict` | the class-directed equality (==): the same code, or equal by the verdict equality of the class |
| `≠ⱽ` | `.111000111011.` | `/=` | `(𝔎 α) → α → α → Verdict` | its negation (/=) |
| `equal_within` | `.111000111100.` | `equal_within` | `(𝔎 α) → ℕ → α → α → Verdict` | the same at a budget |
| `spell` | `.111000111101.` | `spell` | `(𝔎 α) → α → 𝕊` | a value as it is printed in the human notation |

### Finite sets, hereditarily finite sets, definition sets, universal and naive sets, mappings (`lib/finset.imo`)

| spec | bin | human | class | meaning |
|:--:|:--|:--|:--|:--|
| `inˢ` | `.111000111111.` |  | `𝔇 → (𝔏 𝔇) → (𝔏 𝔇)` | a code into a sorted list of codes |
| `mgˢ` | `.111001000000.` |  | `(𝔏 𝔇) → (𝔏 𝔇) → (𝔏 𝔇)` | the merge of two sorted lists |
| `soˢ` | `.111001000001.` |  | `(𝔏 𝔇) → (𝔏 𝔇)` | sorted, without repetition (merge sort) |
| `siˢ` | `.111001000100.` |  | `(𝔇 → 𝔹) → (𝔏 𝔇) → (𝔏 𝔇)` | the codes that pass a test |
| `meˢ` | `.111001000101.` |  | `𝔇 → (𝔏 𝔇) → 𝔹` | is the code in the sorted list? |
| `isˢ` | `.111001000110.` |  | `(𝔇 → 𝔹) → (𝔏 𝔇) → 𝔹` | all codes pass the test and are strictly increasing |
| `to_set` | `.111001000111.` | `to_set` | `(𝔎 α) → (𝔏 α) → (Set α)` | the finite set of the elements of a list |
| `elements` | `.111001001000.` | `elements` | `(𝔎 α) → (Set α) → (𝔏 α)` | the elements of a finite set, in the order of the positions of their codes |
| `cardinality` | `.111001001001.` | `cardinality` | `(Set α) → ℕ` | the number of elements of the code of a finite set |
| `eqˢ` | `.111001001010.` |  | `(𝔎 α) → 𝔇 → (𝔏 𝔇) → (𝔏 𝔇) → Verdict` | equal sets: each element of the one has an equal one in the other (Definition 6.11 (4)) |
| `mvˢ` | `.111001001100.` |  | `(𝔎 α) → 𝔇 → 𝔇 → (𝔏 𝔇) → Verdict` | membership (Definition 8.4): strict on a faithful class, else the disjunction of the equalities |
| `∈ˢ` | `.111001001111.` | `member` | `(𝔎 α) → α → (Set α) → Verdict` | is it an element of the finite set? |
| `⊆ˢ` | `.111001010000.` | `<=` | `(𝔎 α) → (Set α) → (Set α) → Verdict` | is the first set a subset of the second? |
| `∪ˢ` | `.111001010001.` | `union` | `(Set α) → (Set α) → (Set α)` |  |
| `∩ˢ` | `.111001010010.` | `inter` | `(𝔎 α) → (Set α) → (Set α) → (Set α)` |  |
| `∖ˢ` | `.111001010011.` | `setminus` | `(𝔎 α) → (Set α) → (Set α) → (Set α)` |  |
| `set_union` | `.111001010100.` | `set_union` | `(Set (Set α)) → (Set α)` | the union of a set of sets |
| `set_image` | `.111001010101.` | `set_image` | `(𝔎 α) → (𝔎 β) → (α → β) → (Set α) → (Set β)` | the image of a finite set under a function (replacement) |
| `set_filter` | `.111001010110.` | `set_filter` | `(𝔎 α) → (α → 𝔹) → (Set α) → (Set α)` | the elements that pass a test (separation) |
| `set_product` | `.111001010111.` | `set_product` | `(Set α) → (Set β) → (Set (𝔓 α β))` | the set of the pairs |
| `sbˢ` | `.111001011000.` |  | `(𝔏 𝔇) → (𝔏 (𝔏 𝔇))` | the sublists |
| `set_power` | `.111001011001.` | `set_power` | `(Set α) → (Set (Set α))` | the set of all subsets |
| `set_least` | `.111001011010.` | `set_least` | `(𝔎 α) → (Set α) → α` | the element whose code has the least position (Theorem 8.7): the choice of an element of a nonempty set |
| `convˢ` | `.111001011011.` |  | `(𝔎 α) → (𝔎 β) → (Set α) → (Set β)` | the same set in a larger class (a registered embedding, element by element) |
| `isH` | `.111001011101.` | `isH` | `𝔇 → 𝔹` | the representation set: blocks of such codes in increasing position; the blocks are shorter, so the recursion ends |
| `hf_set` | `.111001100000.` | `hf_set` | `(𝔏 HF) → HF` | the set of the given sets; the empty set is hf_set([]) |
| `hf_members` | `.111001100001.` | `hf_members` | `HF → (𝔏 HF)` | the elements of a set |
| `hf_union` | `.111001100010.` | `hf_union` | `HF → HF` | the union of the elements of a set |
| `hf_power` | `.111001100011.` | `hf_power` | `HF → HF` | the power set |
| `hf_pair` | `.111001100100.` | `hf_pair` | `HF → HF → HF` | the ordered pair of set theory {{x}, {x, y}} |
| `hf_rank` | `.111001100101.` | `hf_rank` | `HF → ℕ` | the rank: one more than the greatest rank of an element |
| `hf_ordinal` | `.111001100110.` | `hf_ordinal` | `ℕ → HF` | the von Neumann numeral ν(n) = {ν(0), …, ν(n − 1)} (Example 8.2) |
| `orˢ` | `.111001100111.` |  | `𝔇 → (𝔏 𝔇) → (𝔏 𝔇)` | the numerals ν(0), ν(1), … as long as there are fewer than ν of them; ν(k) is greater than those before it |
| `hf_is_ordinal` | `.111001101000.` | `hf_is_ordinal` | `HF → 𝔹` | the infinite set ω: is it a von Neumann numeral?  (Theorem 8.8, infinity) |
| `∈ᴴ` | `.111001101001.` | `member` | `HF → HF → 𝔹` |  |
| `⊆ᴴ` | `.111001101010.` | `<=` | `HF → HF → 𝔹` |  |
| `hf_of` | `.111001101011.` | `hf_of` | `(𝔎 α) → α → HF` | a finite set of finite sets … is a pure set with the same code; anything else is refused |
| `bits_of` | `.111001101101.` | `bits_of` | `(Set ℕ) → Bits` | a set of natural numbers as one code, with one digit for each number up to the greatest |
| `biᴮ` | `.111001101111.` |  | `ℕ → 𝔇` | 2ᵏ in binary |
| `bits_set` | `.111001110001.` | `bits_set` | `Bits → (Set ℕ)` | the set of natural numbers of a dense code |
| `bsᴮ` | `.111001110010.` |  | `𝔇 → 𝔇 → (𝔏 𝔇)` | the codes of the places of the digits 1, the first place being κ (binary) |
| `built_setᴰ` | `.111001111100.` |  | `𝕊 → 𝕊 → (α → Verdict) → (Dset α)` | { x in C | φ } over a class of codes: the checker writes the binder, the text of φ and the function |
| `setbᴰ` | `.1000101011111.` |  | `(𝔎 α) → 𝕊 → 𝕊 → (α → Verdict) → α → Ω → (Dset α)` | … with φ as a statement about a symbol too; the compiler writes solved_setᴰ for it |
| `solved_setᴰ` | `.1000101100000.` |  | `(𝔎 α) → 𝕊 → 𝕊 → (α → Verdict) → (𝔓 𝔹 (𝔏 𝔇)) → (Dset α)` | the finite set of the solutions, when the statement is solved (Definition 13.8 (1)), else the guard |
| `dset_of` | `.111001111101.` | `dset_of` | `𝕊 → (Guard α) → (Dset α)` | the definition set of a guard; the text says how it is printed |
| `set_within` | `.111001111110.` | `set_within` | `(Dset α) → ℕ → (Dset α)` | the same set with another stored budget |
| `set_modulus` | `.111001111111.` | `set_modulus` | `(Dset α) → ℕ → (Dset α)` | the same set with a modulus: its members have positions at most this number (an obligation of the author) |
| `everyᴷ` | `.111010000000.` |  | `(Dset α)` | all elements of a class |
| `∈ᴰ` | `.111010000001.` | `member` | `α → (Dset α) → Verdict` | the verdict of the guard at the stored budget |
| `nbᴰ` | `.1000110000100.` |  | `(Dset α) → (Dset α) → 𝕊` | the name of one of them that the text of the other does not use for anything else, else a new one |
| `qwᴰ` | `.1000110000000.` |  | `𝕮 → 𝕊 → (𝔓 𝕊 𝕊)` | the rest of a literal that θ opened, with its end, and what follows |
| `euᴰ` | `.1000101100001.` |  | `(Dset α) → (Dset α) → (𝔏 (𝔏 (𝔓 𝔇 α)))` | the elements of a union and of an intersection, when they are known |
| `fiᴰ` | `.1000101100100.` |  | `(Dset α) → (𝔏 (𝔓 𝔇 α)) → (𝔏 (𝔏 (𝔓 𝔇 α)))` | the elements that are in a set; not known when one of these verdicts is 𝐔 |
| `∪ᴰ` | `.111010000100.` | `union` | `(Dset α) → (Dset α) → (Dset α)` |  |
| `∩ᴰ` | `.111010000101.` | `inter` | `(Dset α) → (Dset α) → (Dset α)` |  |
| `∖ᴰ` | `.111010000110.` | `setminus` | `(Dset α) → (Dset α) → (Dset α)` |  |
| `∁ᴰ` | `.111010000111.` | `compl` | `(Dset α) → (Dset α)` |  |
| `set_enum` | `.111010001000.` | `set_enum` | `(𝔎 α) → (Set α) → (Dset α)` | a finite set as a definition set: one case for each member, else false; its modulus is the greatest position |
| `dset_finite` | `.1000101100101.` |  | `(𝔎 α) → (Dset α) → (Set α)` | the conversion of Proposition 8.5 (ii): the elements when they are known, else the scan up to the modulus |
| `set_finite` | `.111010001001.` | `set_finite` | `(𝔎 α) → (Dset α) → (Set α)` | the finite set of a strict definition set with a modulus, by the scan of all codes up to it; else a failure |
| `set_choose` | `.111010001011.` | `set_choose` | `(𝔎 α) → (Dset α) → α` | the member whose code has the least position up to the stored budget; undefined when none is found (Theorem 8.7) |
| `∀ⱽ` | `.111010001101.` | `forall` | `(α → Verdict) → (𝔏 α) → Verdict` |  |
| `∃ⱽ` | `.111010001110.` | `exists` | `(α → Verdict) → (𝔏 α) → Verdict` |  |
| `∀ₛ` | `.111010001111.` | `forall` | `(𝔎 α) → (α → Verdict) → (Set α) → Verdict` |  |
| `∃ₛ` | `.111010010000.` | `exists` | `(𝔎 α) → (α → Verdict) → (Set α) → Verdict` |  |
| `∃ᵦ` | `.111010010001.` | `exists` | `(𝔎 α) → (α → Verdict) → (Dset α) → ℕ → Verdict` |  |
| `∀ᵦ` | `.111010010011.` | `forall` | `(𝔎 α) → (α → Verdict) → (Dset α) → ℕ → Verdict` |  |
| `∃ₘ` | `.111010010100.` | `exists` | `(𝔎 α) → (α → Verdict) → (Dset α) → Verdict` | without  within : up to the modulus of the set, or else to its stored budget |
| `∀ₘ` | `.111010010101.` | `forall` | `(𝔎 α) → (α → Verdict) → (Dset α) → Verdict` |  |
| `set_equal` | `.111010010110.` | `set_equal` | `(𝔎 α) → (Dset α) → (Dset α) → ℕ → Verdict` | the extensional equality of two definition sets at a budget (Definition 12.3) |
| `set_includes` | `.111010011000.` | `set_includes` | `(𝔎 α) → (Dset α) → (Dset α) → ℕ → Verdict` | is the first definition set a subset of the second one, at a budget? |
| `set_modulus_of` | `.111010010111.` | `set_modulus_of` | `(Dset α) → (Dset α) → (Dset α)` | all elements, with the greater of the two moduli when both have one |
| `dsetᴷ` | `.111010011001.` |  | `(𝔎 α) → (𝔎 (Dset α))` | a naming class: its names are guards, printed as the set-builder; they have no code in this record (their code is the quoted program) |
| `dmᴰ` | `.1000110001011.` |  | `(𝔎 α) → 𝕊 → Verdict → α → β → β` | the value β of a function at the argument ξ of its domain (Definition 9.4) |
| `specᴷ` | `.1000110011010.` |  | `𝕊 → Verdict → α → α` | a specification (Definition 13.2 (a), (b)): the narrower domain has to be inside the declared one |
| `dom_set` | `.1000110001100.` | `guarded` | `(𝔎 α) → 𝕊 → (Set α) → α → β → β` |  |
| `dom_dset` | `.1000110001101.` | `guarded` | `(𝔎 α) → 𝕊 → (Dset α) → α → β → β` |  |
| `label_set` | `.111010011011.` | `label`, `label_set` | `(𝔎 α) → 𝕊 → (Set α) → α → α` |  |
| `label_dset` | `.111010011100.` | `label`, `label_dset` | `(𝔎 α) → 𝕊 → (Dset α) → α → α` |  |
| `fun_check` | `.111010100010.` | `fun_check` | `(𝔎 α) → (𝔎 β) → (Set (𝔓 α β)) → Verdict` | the guard fun: equal first components have equal second components |
| `eᵏᴷ` | `.111010100100.` |  | `(𝔎 α) → 𝔇 → 𝔇 → Verdict` | the class-directed equality of two codes |
| `mapᴹ` | `.111010100101.` | `mapping` | `(𝔎 α) → (𝔎 β) → (𝔏 (𝔓 α β)) → (Map α β)` | {a |-> x, b |-> y}: the finite mapping of its maplets; two different values for one argument are refused |
| `of_graph` | `.111010100110.` | `of_graph` | `(𝔎 α) → (𝔎 β) → (Set (𝔓 α β)) → (Map α β)` | a finite set of pairs as a mapping: refused if it is not single-valued |
| `convᴹ` | `.111010100111.` |  | `(𝔎 α) → (𝔎 β) → (𝔎 γ) → (𝔎 δ) → (Map α β) → (Map γ δ)` | the same mapping between larger classes; its pair guard acts through the embeddings |
| `graph_of` | `.111010101000.` | `graph_of` | `(Map α β) → (Set (𝔓 α β))` | the graph of a mapping |
| `guard_map` | `.111010101001.` | `guard_map` | `(𝔎 α) → (𝔎 β) → (α → β → Verdict) → (Map α β) → (Map α β)` | a mapping with a pair guard (a dependent mapping): refused if a pair of its graph is refuted |
| `apᴹ` | `.111010101010.` |  | `(𝔎 α) → (𝔎 β) → (Map α β) → α → β` | application (Definition 9.4): by code; undefined outside the domain, refused when the pair guard refutes the value |
| `a₂ᴹ` | `.111010101011.` |  | `(𝔎 β) → (𝔇 → 𝔇 → Verdict) → 𝔇 → (𝔏 𝔇) → (𝔏 (𝔓 𝔇 Verdict)) → β` | the values in the graph; a refuted one is a failure, else the one of least position |
| `map_domain` | `.111010101101.` | `map_domain` | `(Map α β) → (Set α)` | the set of the arguments that have a value |
| `map_range` | `.111010101110.` | `map_range` | `(Map α β) → (Set β)` | the set of the values |
| `map_compose` | `.111010101111.` | `map_compose` | `(𝔎 β) → (Map β γ) → (Map α β) → (Map α γ)` | the composition: first the second mapping |
| `map_inverse` | `.111010110000.` | `map_inverse` | `(𝔎 α) → (𝔎 β) → (Map α β) → (Map β α)` | the inverse of an injective mapping; refused if it is not injective |
| `is_injective` | `.111010110001.` | `is_injective` | `(𝔎 α) → (𝔎 β) → (Map α β) → Verdict` | do different arguments have different values? |
| `is_total` | `.111010110010.` | `is_total` | `(𝔎 α) → (Map α β) → (Set α) → Verdict` | has every element of the finite set a value? |
| `is_onto` | `.111010110011.` | `is_onto` | `(𝔎 β) → (Map α β) → (Set β) → Verdict` | is every element of the finite set a value? |
| `map_tabulate` | `.111010110100.` | `map_tabulate` | `(𝔎 α) → (𝔎 β) → (α → β) → (Set α) → (Map α β)` | the graph of a function on a finite set (Definition 9.9) |
| `relation_value` | `.1000110100110.` | `relation_value` | `(𝔎 α) → (𝔎 β) → (Dset (𝔓 α β)) → α → β` | the value of least position at an argument, by a search up to the stored budget; undefined when none is found (provisional) |
| `relation_value_upto` | `.1000110101000.` | `relation_value_upto` | `(𝔎 α) → (𝔎 β) → (Dset (𝔓 α β)) → (α → ℕ) → α → β` | the same with a modulus: the values at x have positions at most μ(x), so that undefined is final (Proposition 9.8) |
| `relation_admissible` | `.1000110101001.` | `relation_admissible` | `(𝔎 α) → (𝔎 β) → (Dset (𝔓 α β)) → (α → ℕ) → ℕ → Verdict` | is μ a modulus?  Refuted by a pair ⟨x, y⟩ with pos(y) > μ(x), else open unless the search is exhaustive |
| `relation_is_function` | `.1000110101010.` | `relation_is_function` | `(𝔎 α) → (𝔎 β) → (Dset (𝔓 α β)) → ℕ → Verdict` | the guard fun on a named graph: refuted by two pairs with one argument and different values |
| `tabulation` | `.1000110101011.` | `tabulation` | `(𝔎 α) → (𝔎 β) → (α → β) → (Dset α) → (Dset (𝔓 α β))` | the graph of a function on a definition set: one evaluation for each membership |
| `functions_equal` | `.1000110101100.` | `functions_equal` | `(𝔎 α) → (𝔎 β) → (α → β) → (α → β) → ℕ → Verdict` | the equality of functions at a budget: refuted by an argument with different values (Definition 9.11) |
| `⁇ᴹ` | `.111010110111.` | `? (prefix)` | `(Map α β) → (Map 𝟏 𝟏)` |  |
| `⁉ᴹ` | `.111010111000.` | `!? (prefix)` | `(Map α β) → (Map 𝟏 𝟏)` |  |
| `dynamic` | `.111010111010.` | `dynamic` | `(𝔎 α) → α → Any` | a value together with its class |
| `wdˢ` | `.1000110011100.` |  | `𝕊 → (𝔏 𝕊)` | the names in the name of a class |
| `lvᴬ` | `.1000110011011.` |  | `𝕊 → α → α` | the level rule (Proposition 8.10): the values of a level do not contain the set of all of them |
| `universal_set` | `.111010111101.` | `universal_set` | `(Dset Any)` | the universal set of a level: every value with its class.  Its own level is one higher, so it is not one of its members |
| `any_set` | `.1000110011110.` | `any_set` | `(𝔎 α) → (Dset α) → Sets` |  |
| `cdᴰ` | `.1000110011111.` |  | `(𝔎 α) → (Dset α) → (Dset 𝔇)` | the set of the codes of the elements |
| `any_finite` | `.1000110100011.` | `any_set` | `(𝔎 α) → (Set α) → Sets` |  |
| `eqᴬˢ` | `.1000110100000.` |  | `𝔇 → Sets → Sets → Verdict` | the same class, and the extensional equality |
| `≐ᴬ` | `.1000110100100.` | `==` | `Sets → Sets → Verdict` |  |
| `≠ᴬ` | `.1000110100101.` | `/=` | `Sets → Sets → Verdict` |  |
| `all_sets` | `.1000110100010.` | `all_sets` | `(Dset Sets)` | the set of all sets of a level; it is itself a set of the next level |
| `naive` | `.111010111111.` | `naive` | `(𝔏 (Code → (Code → Code → Verdict) → Verdict)) → Naive` | a family of naive sets that refer to each other by their codes |
| `lwᴺ` | `.1000110110010.` |  | `(Code → (Code → Code → Verdict) → Verdict) → Code → 𝔹` | the law of monotonicity at one code, with the oracles that give one answer everywhere: a decided answer may not change when 𝐔 becomes 𝐓 or 𝐅 |
| `naive_code` | `.111011000000.` | `naive_code` | `ℕ → Code` | the code of the naive set with this index (from 0) in the family |
| `naive_member` | `.111011000001.` | `naive_member` | `Naive → ℕ → Code → Code → Verdict` | mem(N, z, β): undetermined at the budget 0; false when N is not the code of a naive set |
| `nlⱽ` | `.111011000011.` |  | `(𝔏 α) → 𝔇 → (𝔏 α)` | the list from the place ν (binary) on, empty when there is none |
| `naive_is_code` | `.111011000100.` | `naive_is_code` | `Naive → Code → 𝔹` | is it the code of a naive set of the family? |
| `naive_monotone` | `.111011000101.` | `naive_monotone` | `Naive → ℕ → Code → Code → Verdict` | the monotonicity law at one membership up to a budget: refuted when a decided verdict changes |
| `untilⁿ` | `.111011000110.` |  | `ℕ → (𝔏 ℕ)` | the natural numbers below a number |
| `verdict_of` | `.111011001000.` | `verdict_of` | `Ω → Verdict` | the verdict of a statement without free parameters: undetermined when no rule decides it |
| `cmᶜ` | `.111011001001.` |  | `(Cls α) → α → Verdict` | membership in a set over a number class |
| `dom_cls` | `.1000110001110.` | `guarded` | `(𝔎 α) → 𝕊 → (Cls α) → α → β → β` |  |
| `dom_in` | `.1000110010001.` |  | `(𝔎 α) → 𝕊 → (α → Verdict) → (Cls α) → α → β → β` | … with the statement of the membership, as the checker writes it |
| `label_cls` | `.111011001010.` | `label`, `label_cls` | `(𝔎 α) → 𝕊 → (Cls α) → α → α` |  |
| `cls_finite` | `.111011001011.` | `cls_finite` | `(𝔎 α) → (Cls α) → (Set α)` | the finite set, when its elements are known; else a failure (Proposition 8.5 (ii)) |
| `cls_dset` | `.111011001101.` | `cls_dset` | `(𝔎 α) → (Cls α) → (Dset α)` | the same set as a guard on the elements of the class |
| `cls_enum` | `.111011001110.` | `cls_enum` | `(𝔎 α) → (Set α) → (Cls α)` | a finite set over a number class as a set term { a, b, … } (Proposition 8.5 (i)) |
| `∃ᶜ` | `.111011001111.` | `exists` | `(𝔎 α) → (α → Verdict) → (Cls α) → Verdict` |  |
| `∀ᶜ` | `.111011010000.` | `forall` | `(𝔎 α) → (α → Verdict) → (Cls α) → Verdict` |  |
| `∃ᵝ` | `.111011010001.` | `exists` | `(𝔎 α) → (α → Verdict) → (Cls α) → ℕ → Verdict` |  |
| `∀ᵝ` | `.111011010010.` | `forall` | `(𝔎 α) → (α → Verdict) → (Cls α) → ℕ → Verdict` |  |

### Classes given by constructors, by a record, by a normal form; rings and fields on them; structures and their (`lib/struct.imo`)

| spec | bin | human | class | meaning |
|:--:|:--|:--|:--|:--|
| `pfᴰ` | `.111011010011.` |  | `(𝔏 𝔇) → 𝔇` | a node: the concatenation of the blocks |
| `fsᴰ` | `.111011010100.` |  | `(𝔏 𝔇) → 𝔇` | the first block, 0 when there is none |
| `ntᴰ` | `.111011010101.` |  | `(𝔏 𝔇) → 𝔇 → 𝔇` | the block at a place (binary), 0 when there is none |
| `lnᴰ` | `.111011010110.` |  | `(𝔏 α) → 𝔇` | the length in binary |
| `orderingᴷ` | `.111011011000.` |  | `(𝔎 𝔒)` | the enumeration less | equal | greater |
| `cdᴷ` | `.111011011001.` |  | `(𝔎 α) → (𝔎 (𝔗 α))` | the Cayley–Dickson family: a leaf (constructor 0) or two halves (constructor 1) |
| `naᴷ` | `.111011011111.` |  | `𝔹 → 𝕊 → (𝔏 𝕊) → 𝕊` | a name applied to spelled arguments |
| `sbᴷ` | `.1000110111010.` |  | `𝕮 → 𝕮` | a name x1 of the human notation is x₁ in the spec notation, where a digit belongs to a number |
| `rnᴷ` | `.1000101100111.` |  | `𝕊 → (𝔎 α)` | the record of a literal that is read back: only the name of its class is in the code, so a class of the program shows its codes |
| `quᴷ₅` | `.111011100011.` |  | `𝔹 → 𝔔 → 𝕊` | (the output of a statement is written by the host, which knows the names of the symbols; inside the text of another value its code stands between two marks, and the host puts the statement there) |
| `clsᴷ` | `.111011100110.` |  | `(𝔎 α) → (𝔎 (Cls α))` | a set over a number class: its name is the code of the set term; the same name is the same set, else the equality is not decided here |
| `indexᴷ` | `.111011100111.` |  | `ℕ` | the index of the approximation that is printed (--n); the host gives it |
| `streamᴷ` | `.111011101000.` |  | `(𝔎 α) → (𝔎 (𝔖 α))` | a sequence that is given by a program: it is printed and coded by its element at the index --n; its equality is never decided here |
| `lazy` | `.111011101010.` | `lazy` | `(𝔏 α) → (LList α)` | a finite list as a lazy list (the registered embedding) |
| `lazy_stream` | `.111011101011.` | `lazy_stream` | `(𝔖 α) → (LList α)` | a stream as a lazy list |
| `lazy_cons` | `.111011101100.` | `lazy_cons` | `α → (LList α) → (LList α)` | one more element in front |
| `lazy_take` | `.111011101101.` | `lazy_take` | `ℕ → (LList α) → (𝔏 α)` | the first elements |
| `force` | `.111011101110.` | `force` | `(LList α) → (𝔏 α)` | all elements, as a finite list: diverges for an infinite list |
| `foce′` | `.111011101111.` |  | `(LList α) → ((𝔏 α) → (𝔏 α)) → (𝔏 α)` | no cell is given back before the end is reached |
| `llᴷ` | `.111011110001.` |  | `(𝔎 α) → 𝔇 → 𝔇 → (LList α) → (LList α) → Verdict` | true when both end after equal elements, false at the first difference, undetermined at the budget |
| `fdᴷ` | `.111011110010.` |  | `(𝔎 α) → (𝔎 𝟏)` | the record of a field, without its class |
| `asᴰ` | `.111011110011.` |  | `α → β` | (for the reader) a value under the class that a declaration gives it |
| `dataᴷ` | `.111011110101.` |  | `𝕊 → (𝔏 (𝔎 𝟏)) → (𝔏 (𝔓 𝕊 (𝔏 (𝔎 𝟏)))) → (𝔎 α)` | name, the fields that do not mention the class, the constructors with the records of their fields |
| `ucᴰ` | `.111011111001.` |  | `(𝔏 α) → 𝔹` | is there exactly one constructor? |
| `knᴰ` | `.111011111110.` |  | `ℕ → (𝔏 𝔇) → α` | a constructor of several: its tag and its fields |
| `tgᴰ` | `.111011111111.` |  | `ℕ → 𝔇` | the tag pos⁻¹(i) |
| `unᴰ` | `.111100000001.` |  | `𝔇 → 𝔇 → 𝔇` | a small number of base i − 1 in binary, by counting |
| `roᴰ` | `.111100000010.` |  | `ℕ → (𝔏 𝔇) → α` | the only constructor of a class: its fields |
| `isᴰ` | `.111100000011.` |  | `ℕ → α → 𝔹` | is it a value of this constructor? |
| `pjᴰ` | `.111100000100.` |  | `(𝔎 β) → ℕ → ℕ → α → β` | the field at a place of a constructor; outside it the value of the code 0 (Proposition 14.7) |
| `tree` | `.111100001000.` | `tree` | `(𝔎 α) → α → (𝔏 (Tree α)) → (Tree α)` | a rooted ordered tree: the label of the root and the list of its subtrees |
| `tree_label` | `.111100001001.` | `tree_label` | `(𝔎 α) → (Tree α) → α` | the label of the root |
| `tree_children` | `.111100001010.` | `tree_children` | `(𝔎 α) → (Tree α) → (𝔏 (Tree α))` | the subtrees below the root |
| `tree_size` | `.111100001011.` | `tree_size` | `(𝔎 α) → (Tree α) → ℕ` | the number of nodes |
| `rnᴰ` | `.111100001100.` |  | `𝕊 → 𝕊 → (𝔎 α) → (𝔎 β)` | the record under the name ν of the new class, whose constructor is to_κ |
| `toᴰ` | `.111100001101.` |  | `𝕊 → (𝔎 α) → α → β` | a value of the old class in the new one, whose name is ν: refused when its code is not in the representation set |
| `subclass` | `.111100001110.` | `subclass` | `(𝔎 α) → (α → 𝔹) → (𝔎 α)` | the elements that pass a test, with the codes of the class (Proposition 15.19) |
| `quotient` | `.111100001111.` | `quotient` | `(𝔎 α) → (α → α) → (𝔎 α)` | the quotient by a normal form (Definition 14.11): the codes that are their own normal form; the encoder normalises |
| `setoid` | `.111100010000.` | `setoid` | `(𝔎 α) → (α → α → Verdict) → (𝔎 α)` | the quotient by an equivalence without a normal form (Definition 14.15): a naming class with this equality |
| `transport` | `.111100010001.` | `transport` | `(𝔎 α) → (Code → Code) → (Code → Code) → (Code → 𝔹) → (𝔎 α)` | the same values with other codes: ι, its inverse, and the new representation set |
| `transport_on` | `.111100010010.` | `transport_on` | `(𝔎 α) → (Code → Code) → (Code → Code) → (Code → 𝔹) → Modulus → (𝔎 α)` | … with a modulus: all codes of the class have positions at most this |
| `lwᴰ` | `.111100010011.` |  | `𝕊 → (𝔇 → 𝔹) → (𝔇 → 𝔇) → (𝔇 → 𝔇) → (𝔇 → 𝔹) → Modulus → Verdict` | the laws of Definition 7.6 on the codes up to the modulus, or on a sample of 64 |
| `l₃ᴰ` | `.111100010101.` |  | `𝕊 → 𝔇 → 𝕊 → 𝕊 → 𝔹` | the laws at the code ζ, when nothing is said against them |
| `l₄ᴰ` | `.1000110111011.` |  | `𝔹 → (𝔇 → 𝔹) → (𝔇 → 𝔇) → 𝔇 → 𝔇 → 𝕊 → 𝕊 → 𝕊 → 𝕊` | what is wrong with the image η of the code ζ, if ζ is in the set at all: it is outside the other set, or it does not come back |
| `code_record` | `.111100010111.` | `code_record` | `(Code → 𝔹) → (𝔎 Code)` | a class of raw codes with this representation set |
| `print_with` | `.111100011000.` | `print_with` | `(𝔎 α) → (α → 𝕊) → (𝔎 α)` | the same record with another printer |
| `is_certified` | `.111100011001.` | `is_certified` | `(𝔎 α) → α → Verdict` | are the laws of the class of this value proved or checked on all its codes? |
| `is_faithful` | `.111100011010.` | `is_faithful` | `(𝔎 α) → α → 𝔹` | has every value of the class of this value one code only? |
| `scᴷ` | `.111100011100.` |  | `(𝔎 α) → 𝔇` | the code of a static parameter |
| `snᴷ` | `.111100011101.` |  | `(𝔎 α) → ℕ` | its value as a number |
| `rr` | `.10110001011.` | `rr` | `α → α → (α → α → α) → (α → α) → (α → α → α) → (α → (𝔏 α)) → Verdict → (𝕽 α)` |  |
| `one_of` | `.111100100111.` | `one_of` | `ℚ[i] → 𝔹` |  |
| `⊕ᴷ` | `.111100101100.` | `+` | `(𝔎 α) → (𝕽 α) → α → α → α` |  |
| `⊟ᴷ` | `.111100101101.` | `-` | `(𝔎 α) → (𝕽 α) → α → α → α` |  |
| `⊖ᴷ` | `.111100101110.` | `- (prefix)` | `(𝔎 α) → (𝕽 α) → α → α` |  |
| `⊗ᴷ` | `.111100101111.` | `*` | `(𝔎 α) → (𝕽 α) → α → α → α` |  |
| `÷ᴷ` | `.111100110000.` | `/` | `(𝔎 α) → (𝕽 α) → α → α → α` | x/0 = 0 as for the numbers; an element without an inverse is refused |
| `↑ᴷ` | `.111100110010.` | `^` | `(𝔎 α) → (𝕽 α) → α → ℤ → α` | a power; a negative one takes the inverse first |
| `pwᴿ` | `.111100110011.` |  | `(𝕽 α) → α → 𝔇 → α` | by the binary digits of the exponent, the lowest first |
| `zeᴿ` | `.111100110001.` |  | `(𝔎 α) → (𝕽 α) → α → 𝔹` | is it zero?  (decided by the equality of the class) |
| `of_int` | `.111100110100.` | `of_int` | `(𝔎 α) → (𝕽 α) → ℤ → α` | the integer n as an element of a ring, n times 1; the class of the result is the declared one |
| `inverse_of` | `.111100110110.` | `inverse_of` | `(𝔎 α) → (𝕽 α) → α → (𝔏 α)` | the list of the inverse of an element of a ring, empty when it has none |
| `is_field` | `.111100110111.` | `is_field` | `(𝔎 α) → (𝕽 α) → α → Verdict` | is the class of this value registered as a field? |
| `mnᴷ` | `.111100111001.` |  | `(𝔎 α) → ℕ` | the modulus, at least 1 |
| `mdᴷ` | `.111100111011.` |  | `(𝔎 α) → ℤ → ℕ` | the remainder, from 0 to n − 1 |
| `zmod` | `.111100111100.` | `zmod` | `(𝔎 α) → ℤ → (Zmod α)` | the residue class of an integer; its modulus is that of the declared class |
| `residue` | `.111100111101.` | `residue` | `(Zmod α) → ℕ` | the least natural number in a residue class |
| `trᴾ` | `.111101000001.` |  | `(𝔎 α) → (𝕽 α) → (𝔏 α) → (𝕻 α)` | without the zeros at the end |
| `polynomial` | `.111101000010.` | `polynomial` | `(𝔎 α) → (𝕽 α) → (𝔏 α) → (𝕻 α)` | the polynomial with these coefficients, lowest degree first |
| `coefficients` | `.111101000011.` | `coefficients` | `(𝕻 α) → (𝔏 α)` | the coefficients of a polynomial, lowest degree first |
| `poly_x` | `.111101000100.` | `poly_x` | `(𝔎 α) → (𝕽 α) → (𝕻 α)` | the indeterminate x; its class is the declared one |
| `poly_const` | `.111101000101.` | `poly_const` | `(𝔎 α) → (𝕽 α) → α → (𝕻 α)` | a constant polynomial |
| `poly_degree` | `.111101000110.` | `poly_degree` | `(𝕻 α) → ℤ` | the degree; −1 for the zero polynomial |
| `poly_value` | `.111101000111.` | `poly_value` | `(𝔎 α) → (𝕽 α) → (𝕻 α) → α → α` | the value of a polynomial at an element of the ring |
| `poly_divmod` | `.111101001011.` | `poly_divmod` | `(𝔎 α) → (𝕽 α) → (𝕻 α) → (𝕻 α) → (𝔓 (𝕻 α) (𝕻 α))` | quotient and remainder by a polynomial whose leading coefficient has an inverse; (0, p) for a division by 0 |
| `subᴾ` | `.111101001101.` |  | `(𝔏 α) → (𝔏 α) → (𝔏 α)` | ξ from the place #η on: one entry for each step of the division after the first |
| `dmᴾ` | `.111101001100.` |  | `(𝔎 α) → (𝕽 α) → (𝔏 α) → α → (𝔏 α) → (𝔏 α) → (𝔏 α) → (𝔓 (𝕻 α) (𝕻 α))` | on the reversed lists: one step for each entry of the counter σ |
| `poly_quo` | `.111101001111.` | `poly_quo` | `(𝔎 α) → (𝕽 α) → (𝕻 α) → (𝕻 α) → (𝕻 α)` | the quotient |
| `poly_rem` | `.111101010000.` | `poly_rem` | `(𝔎 α) → (𝕽 α) → (𝕻 α) → (𝕻 α) → (𝕻 α)` | the remainder |
| `poly_monic` | `.111101010001.` | `poly_monic` | `(𝔎 α) → (𝕽 α) → (𝕻 α) → (𝕻 α)` | divided by the leading coefficient |
| `poly_gcd` | `.111101010010.` | `poly_gcd` | `(𝔎 α) → (𝕽 α) → (𝕻 α) → (𝕻 α) → (𝕻 α)` | the monic greatest common divisor over a field; 0 for two zeros |
| `poly_egcd` | `.111101010011.` | `poly_egcd` | `(𝔎 α) → (𝕽 α) → (𝕻 α) → (𝕻 α) → (𝔓 (𝕻 α) (𝕻 α))` | (g, s) with g a greatest common divisor of a and m and s·a = g modulo m |
| `poly_derivative` | `.111101010101.` | `poly_derivative` | `(𝔎 α) → (𝕽 α) → (𝕻 α) → (𝕻 α)` | the formal derivative |
| `msᴾ` | `.111101011000.` |  | `(𝔎 α) → (𝕽 α) → (𝔎 β) → (𝕻 α)` | the modulus from its static code |
| `pmᴷ` | `.111101011001.` |  | `𝕊 → 𝕊 → (𝔎 α) → (𝕽 α) → (𝕻 α) → (𝔎 γ)` | (the record, for a name, the name of the constructor, and the modulus) |
| `stᴾ` | `.111101011010.` |  | `(𝔏 α) → (𝔏 α) → 𝔹` | is the first list shorter? |
| `polymod` | `.111101011110.` | `polymod` | `(𝔎 α) → (𝕽 α) → (𝔎 β) → (𝔏 α) → (PolyMod α β)` | the class of a polynomial modulo the modulus of the declared class |
| `lift_polynomial` | `.111101011111.` | `lift_polynomial` | `(PolyMod α β) → (𝕻 α)` | the representative of least degree |
| `gf_element` | `.111101100100.` | `gf_element` | `(𝔎 α) → (𝔎 β) → (𝔏 ℤ) → (GF α β)` | the element of a finite field with these coefficients, lowest degree first |
| `gf_coefficients` | `.111101100101.` | `gf_coefficients` | `(GF α β) → (𝔏 ℕ)` | the coefficients of an element, lowest degree first |
| `all_elements` | `.111101100110.` | `all_elements` | `(𝔎 α) → ℕ → (𝔏 α)` | the elements of a class whose codes have positions at most this number, in the order of the codes |
| `rwᴹ` | `.111101101010.` |  | `ℕ → ℕ → (𝔏 α) → (𝔏 (𝔏 α))` | the rows |
| `matrix` | `.111101101011.` | `matrix` | `(𝔎 α) → (𝔎 β) → (𝔎 γ) → (𝔏 (𝔏 γ)) → (Mat α β γ)` | the matrix with these rows; its size is that of the declared class |
| `matrix_rows` | `.111101101100.` | `matrix_rows` | `(𝔎 α) → (𝔎 β) → (Mat α β γ) → (𝔏 (𝔏 γ))` | the rows of a matrix |
| `matrix_transpose` | `.111101101101.` | `matrix_transpose` | `(𝔎 α) → (𝔎 β) → (Mat α β γ) → (Mat β α γ)` | the transposed matrix |
| `matrix_product` | `.111101101110.` | `*`, `matrix_product` | `(𝔎 α) → (𝔎 β) → (𝔎 γ) → (𝕽 δ) → (Mat α β δ) → (Mat β γ δ) → (Mat α γ δ)` | the product of an m×n matrix and an n×k matrix |
| `clᴹ` | `.111101110000.` |  | `ℕ → ℕ → (𝔏 α) → (𝔏 (𝔏 α))` | the columns; empty ones when there is no row |
| `idᴹ` | `.111101110001.` |  | `(𝕽 α) → ℕ → (𝔏 α)` | the entries of the identity matrix |
| `matᴿ` | `.111101110010.` |  | `(𝔎 α) → (𝔎 β) → (𝕽 β) → (𝕽 (Mat α α β))` | the square matrices are a ring; inverses are found by elimination when the entries are in a field |
| `row_reduce` | `.111101110100.` | `row_reduce` | `(𝔎 α) → (𝕽 α) → ℕ → (𝔏 (𝔏 α)) → (𝔓 (𝔏 ℕ) (𝔏 (𝔏 α)))` |  |
| `rdᴹ` | `.111101110101.` |  | `(𝔎 α) → (𝕽 α) → ℕ → ℕ → (𝔏 (𝔏 α)) → (𝔏 ℕ) → (𝔏 (𝔏 α)) → (𝔓 (𝔏 ℕ) (𝔏 (𝔏 α)))` | κ the column, π the pivots found, δ the rows done (last first) |
| `fpᴹ` | `.111101110110.` |  | `(𝔎 α) → (𝕽 α) → ℕ → (𝔏 (𝔏 α)) → (𝔏 (𝔏 α)) → (𝔏 (𝔏 α))` | a row with a nonzero entry in the column, in front of the others; empty when there is none |

### The standard classes of the mathematical domains (docs/spec §15, Axioms A28–A30): Fact, Qbar, Sub, Ideal, Dist, (`lib/domain.imo`)

| spec | bin | human | class | meaning |
|:--:|:--|:--|:--|:--|
| `fin_dm` | `.111101111010.` |  | `(𝔏 (𝔓 ℤ[i] ℕ)) → 𝔹` | strictly increasing |
| `factored` | `.111101111110.` | `factored` | `ℤ[i] → (𝔏 (𝔓 ℤ[i] ℕ)) → Fact` | the factorisation with this unit and these pairs (prime, exponent); refused unless it is the canonical one |
| `factorisation` | `.111101111111.` | `factorisation` | `ℤ[i] → Fact` | the factorisation of a nonzero Gaussian integer |
| `fact_unit` | `.111110000000.` | `fact_unit` | `Fact → ℤ[i]` | the unit of a factorisation |
| `fact_primes` | `.111110000001.` | `fact_primes` | `Fact → (𝔏 (𝔓 ℤ[i] ℕ))` | the pairs (prime, exponent) of a factorisation |
| `fact_value` | `.111110000010.` | `fact_value` | `Fact → ℤ[i]` | the number: the unit times the prime powers |
| `fact_product` | `.111110000011.` | `fact_product` | `Fact → Fact → Fact` | the product of two factorisations, by adding exponents |
| `rel_dm` | `.111110000111.` |  | `ℚ[i][x] → 𝔹` | are all coefficients real? |
| `poly_factorisation` | `.1000110111101.` | `poly_factorisation` | `(𝕻 ℚ[i]) → (𝔓 ℚ[i] (𝔏 (𝔓 (𝕻 ℚ[i]) ℕ)))` | (Proposition 15.9) p = c·Π fᵏ as (c, [(f, k)]): the f are monic and irreducible over ℚ(i), by degree and then by their codes |
| `mul_dm` | `.1000110111110.` |  | `ℚ[i][x] → ℚ[i][x] → ℕ` | how often the second divides the first |
| `abo_dm` | `.111110001001.` |  | `ℚ[i] → ℚ` | |Re| + |Im|, at least the absolute value |
| `rnd_dm` | `.111110001100.` |  | `ℕ → ℚ[i] → ℚ[i]` | rounded to a multiple of 1/n |
| `rup_dm` | `.111110001101.` |  | `ℚ → ℚ` | a radius rounded up to 1/n, or to 0 |
| `mt_dm` | `.111110001111.` |  | `(𝔓 ℚ[i] ℚ) → (𝔓 ℚ[i] ℚ) → 𝔹` | do two discs meet? |
| `pw_dm` | `.111110010000.` |  | `(α → α → 𝔹) → (𝔏 α) → 𝔹` | does a relation hold for every two elements? |
| `sx_dm` | `.111110010100.` |  | `(𝔏 (𝔓 ℚ ℚ)) → (𝔓 ℚ[i] ℚ) → (𝔏 (𝔓 ℚ ℚ))` | the isolated real roots that twice the real part of a point of the disc can be |
| `or_dm` | `.111110010110.` |  | `ℚ[i][x] → ℕ → (𝔏 (𝔓 ℚ[i] ℚ))` | the discs of all roots in their order, at least at this precision |
| `tb_dm` | `.111110011000.` |  | `ℚ[i][x] → (𝔖 (𝔏 (𝔓 ℚ[i] ℚ)))` | the discs of all roots at the precisions 8, 16, 32, … |
| `algebraic` | `.111110011110.` | `algebraic` | `(𝔏 ℚ[i]) → ℕ → Qbar` | the k-th root, in the order of real and then imaginary part, of an irreducible polynomial over ℚ(i), its coefficients lowest degree first |
| `algebraic_of` | `.111110011111.` | `algebraic_of` | `ℚ[i] → Qbar` | a Gaussian rational as an algebraic number, the root of x − a (the registered embedding) |
| `minimal_polynomial` | `.111110100000.` | `minimal_polynomial` | `Qbar → (𝕻 ℚ[i])` | the monic irreducible polynomial over ℚ(i) of an algebraic number |
| `rt_dm` | `.111110100001.` |  | `Qbar → 𝔹` | in ℚ(i) |
| `dq_dm` | `.111110100011.` |  | `Qbar → (𝔖 (𝔓 ℚ[i] ℚ))` | smaller and smaller discs about the number |
| `lc_dm` | `.111110100101.` |  | `(𝔏 (𝔓 ℚ[i][x] (𝔖 (𝔏 (𝔓 ℚ[i] ℚ))))) → (𝔖 (𝔏 (𝔓 ℚ[i] ℚ))) → Qbar` | the root of one of these irreducible polynomials that lies in the discs of a number |
| `ks_dm` | `.111110100111.` |  | `(𝔏 (𝔏 ℚ[i])) → (𝔏 (𝔓 ℚ[i][x] (𝔖 (𝔏 (𝔓 ℚ[i] ℚ)))))` | the irreducible factors of a characteristic polynomial |
| `algebraic_sum` | `.111110101000.` | `algebraic_sum` | `Qbar → Qbar → Qbar` | the sum |
| `sh_dm` | `.111110101001.` |  | `Qbar → ℚ[i] → Qbar` | a translation keeps the order of the roots |
| `algebraic_negative` | `.111110101010.` | `algebraic_negative` | `Qbar → Qbar` | the negative: the order of the roots is reversed |
| `algebraic_product` | `.111110101100.` | `algebraic_product` | `Qbar → Qbar → Qbar` | the product |
| `sc_dm` | `.111110101101.` |  | `Qbar → ℚ[i] → Qbar` | times a Gaussian rational |
| `sm_dm` | `.111110101110.` |  | `ℚ[i][x] → ℚ[i] → ℚ[i][x]` | ζⁿ·m(x/ζ) |
| `algebraic_conjugate` | `.111110101111.` | `algebraic_conjugate` | `Qbar → Qbar` | the complex conjugate |
| `algebraic_inverse` | `.111110110000.` | `algebraic_inverse` | `Qbar → Qbar` | the inverse; 0 for 0 |
| `qbarᴿ` | `.111110110001.` |  | `(𝕽 Qbar)` | the field of the algebraic numbers |
| `algebraic_less` | `.111110110010.` | `algebraic_less` | `Qbar → Qbar → 𝔹` | the order by real part, then by imaginary part |
| `ix_dm` | `.111110110011.` |  | `(𝔖 (𝔏 (𝔓 ℚ[i] ℚ))) → (𝔖 (𝔓 ℚ[i] ℚ)) → ℕ` | the place of a number among the roots of a square-free multiple of its polynomial |
| `algebraic_roots` | `.111110110100.` | `algebraic_roots` | `(𝔏 ℚ[i]) → (𝔏 Qbar)` | all complex roots of a nonzero polynomial over ℚ(i), each as often as its multiplicity, in this order |
| `algebraic_value` | `.111110110111.` | `algebraic_value` | `Qbar → ℝ[i]` | the number as a lazy complex number, element n within 2⁻ⁿ (the embedding into the Cauchy names) |
| `spectrum` | `.111110111001.` | `spectrum` | `(𝔏 (𝔏 ℚ[i])) → (𝔏 Qbar)` | the eigenvalues of a square matrix over ℚ(i) with their multiplicities, in the canonical order |
| `subspace` | `.111110111101.` | `subspace` | `(𝔎 α) → (𝔎 β) → (𝕽 β) → (𝔏 (𝔏 β)) → (Sub α β)` | the subspace of Cⁿ spanned by vectors; n and C are those of the declared class |
| `subspace_basis` | `.111110111110.` | `subspace_basis` | `(Sub α β) → (𝔏 (𝔏 β))` | the reduced basis |
| `subspace_dimension` | `.111110111111.` | `subspace_dimension` | `(Sub α β) → ℕ` | the dimension |
| `subspace_sum` | `.111111000000.` | `subspace_sum` | `(𝔎 α) → (𝔎 β) → (𝕽 β) → (Sub α β) → (Sub α β) → (Sub α β)` | the sum of two subspaces |
| `subspace_orthogonal` | `.111111000001.` | `subspace_orthogonal` | `(𝔎 α) → (𝔎 β) → (𝕽 β) → (Sub α β) → (Sub α β)` | the vectors v with Σ vⱼwⱼ = 0 for every w of the subspace |
| `en_dm` | `.111111000010.` |  | `(𝕽 β) → (𝔏 ℕ) → (𝔏 (𝔏 β)) → ℕ → ℕ → β` | the entry in the column κ of the row whose pivot is in the column ω |
| `subspace_intersection` | `.111111000011.` | `subspace_intersection` | `(𝔎 α) → (𝔎 β) → (𝕽 β) → (Sub α β) → (Sub α β) → (Sub α β)` | the intersection |
| `subspace_contains` | `.111111000100.` | `subspace_contains` | `(𝔎 α) → (𝔎 β) → (𝕽 β) → (Sub α β) → (𝔏 β) → 𝔹` | is a vector in the subspace? |
| `ideal` | `.111111001001.` | `ideal` | `(𝔎 α) → (𝔏 ℚ[i][𝐱]) → (Ideal α)` | the ideal generated by polynomials, each a list of terms (coefficient, exponents) |
| `ideal_basis` | `.111111001010.` | `ideal_basis` | `(Ideal α) → (𝔏 ℚ[i][𝐱])` | the reduced Gröbner basis |
| `ideal_has` | `.111111001011.` | `ideal_has` | `(𝔎 α) → (Ideal α) → ℚ[i][𝐱] → 𝔹` | is a polynomial in the ideal? |
| `ideal_sum` | `.111111001100.` | `ideal_sum` | `(𝔎 α) → (Ideal α) → (Ideal α) → (Ideal α)` | the sum of two ideals |
| `ideal_product` | `.111111001101.` | `ideal_product` | `(𝔎 α) → (Ideal α) → (Ideal α) → (Ideal α)` | the product of two ideals |
| `outcomes` | `.111111010001.` | `outcomes` | `(𝔎 α) → (Dist α) → (𝔏 (𝔓 α ℚ))` | the pairs (outcome, probability) |
| `distribution` | `.111111010010.` | `distribution` | `(𝔎 α) → (𝔏 (𝔓 α ℚ)) → (Dist α)` | the finite probability space with these weights; the weights of equal outcomes are added, weights 0 are dropped |
| `uniform` | `.111111010100.` | `uniform` | `(𝔎 α) → (𝔏 α) → (Dist α)` | equal weights for the elements of a list |
| `probability` | `.111111010101.` | `probability` | `(𝔎 α) → (Dist α) → (α → 𝔹) → ℚ` | the probability of an event |
| `expectation` | `.111111010110.` | `expectation` | `(𝔎 α) → (Dist α) → (α → ℚ) → ℚ` | the mean of a function of the outcome |
| `dist_image` | `.111111010111.` | `dist_image` | `(𝔎 α) → (𝔎 β) → (Dist α) → (α → β) → (Dist β)` | the distribution of a function of the outcome |
| `dist_chain` | `.111111011000.` | `dist_chain` | `(𝔎 α) → (𝔎 β) → (Dist α) → (α → (Dist β)) → (Dist β)` | first an outcome of the first space, then one of the space that belongs to it |
| `dist_product` | `.111111011001.` | `dist_product` | `(𝔎 α) → (𝔎 β) → (Dist α) → (Dist β) → (Dist (𝔓 α β))` | the product space of independent experiments |
| `dist_given` | `.111111011010.` | `dist_given` | `(𝔎 α) → (Dist α) → (α → 𝔹) → (Dist α)` | the conditional distribution under an event of positive probability |
| `dc_dm` | `.111111011111.` |  | `(𝔏 Ord) → 𝔹` | strictly decreasing |
| `ort_dm` | `.111111100011.` |  | `(𝔓 Ord ℕ) → 𝕊` | one term in the human notation |
| `ordinal` | `.111111100100.` | `ordinal` | `ℕ → Ord` | a natural number as an ordinal (the registered embedding) |
| `ordinal_omega` | `.111111100101.` | `ordinal_omega` | `Ord` | ω, the first infinite ordinal |
| `ordinal_omega_power` | `.111111100110.` | `ordinal_omega_power` | `Ord → Ord` | ω^β |
| `ordinal_of` | `.111111100111.` | `ordinal_of` | `(𝔏 (𝔓 Ord ℕ)) → Ord` | the ordinal with these pairs (exponent, coefficient); refused unless the exponents decrease and the coefficients are positive |
| `ordinal_terms` | `.111111101000.` | `ordinal_terms` | `Ord → (𝔏 (𝔓 Ord ℕ))` | the pairs (exponent, coefficient) of the Cantor normal form |
| `ordinal_compare` | `.111111100000.` | `ordinal_compare` | `Ord → Ord → 𝔒` | less, equal or greater |
| `ordinal_sum` | `.111111101001.` | `+`, `ordinal_sum` | `Ord → Ord → Ord` | the sum |
| `ordinal_product` | `.111111101011.` | `*`, `ordinal_product` | `Ord → Ord → Ord` | the product |
| `ordinal_power` | `.111111101100.` | `^`, `ordinal_power` | `Ord → ℕ → Ord` | the power with a natural exponent |
| `hereditary_ordinal` | `.111111101101.` | `hereditary_ordinal` | `ℕ → ℕ → Ord` | the number n written in hereditary base b ≥ 2, with ω in the place of b |
| `hv_dm` | `.111111101111.` |  | `ℕ → Ord → ℕ` | the value with a base in the place of ω |
| `goodstein` | `.111111110000.` | `goodstein` | `ℕ → ℕ → (𝔏 ℕ)` | the first terms of the Goodstein sequence of a number; it stops at 0 (and always reaches it, which Peano arithmetic does not prove) |
| `graph` | `.111111110111.` | `graph` | `(𝔎 α) → (Set α) → (Set (𝔓 α α)) → (Graph α)` | the directed graph with these vertices and edges |
| `graph_vertices` | `.111111111000.` | `graph_vertices` | `(Graph α) → (Set α)` | the vertices |
| `graph_edges` | `.111111111001.` | `graph_edges` | `(Graph α) → (Set (𝔓 α α))` | the edges |
| `graph_levels` | `.111111111010.` | `graph_levels` | `(𝔎 α) → (Graph α) → α → (𝔏 (Set α))` | breadth-first search: the vertices at the distances 0, 1, 2, … from a vertex |
| `gl_dm` | `.111111111011.` |  | `(𝔏 𝔇) → (𝔏 𝔇) → (𝔏 𝔇) → (𝔏 (𝔏 𝔇))` | ε the edges, σ the vertices seen, φ the last level |
| `graph_distance` | `.111111111100.` | `graph_distance` | `(𝔎 α) → (Graph α) → α → α → (𝔏 ℕ)` | the length of a shortest path, as a list that is empty when there is no path |
| `perm_group` | `.1000000000011.` | `perm_group` | `(𝔏 (𝔏 ℕ)) → PermGroup` | the group generated by permutations, each the list of the images of 0, 1, … |
| `perm_group_generators` | `.1000000000100.` | `perm_group_generators` | `PermGroup → (𝔏 (𝔏 ℕ))` | the generators |
| `chn_dm` | `.1000000000101.` |  | `ℕ → (𝔏 (𝔏 ℕ)) → ℕ → (𝔏 (𝔏 (𝔓 ℕ (𝔏 ℕ))))` | for each point the orbit under the stabiliser of the points before it, with a transversal |
| `obt_dm` | `.1000000001000.` |  | `(𝔏 (𝔏 ℕ)) → (𝔏 (𝔓 ℕ (𝔏 ℕ))) → (𝔏 (𝔓 ℕ (𝔏 ℕ))) → (𝔏 (𝔓 ℕ (𝔏 ℕ)))` | σ the points found, φ those to be continued |
| `tr_dm` | `.1000000000111.` |  | `(𝔏 (𝔓 ℕ (𝔏 ℕ))) → ℕ → (𝔏 ℕ)` | the element of the transversal that takes the first point to this one |
| `sfl_dm` | `.1000000000110.` |  | `(𝔏 (𝔏 ℕ)) → (𝔏 (𝔏 ℕ))` | Sims' filter: at most one generator for each pair (point, image), with the same group |
| `mvd_dm` | `.1000000001011.` |  | `(𝔏 ℕ) → ℕ → (𝔏 ℕ)` | the first point that is moved |
| `perm_group_order` | `.1000000001101.` | `perm_group_order` | `PermGroup → ℕ` | the number of elements, without listing them |
| `perm_group_has` | `.1000000001111.` | `perm_group_has` | `PermGroup → (𝔏 ℕ) → 𝔹` | is a permutation in the group? |
| `word_problem` | `.1000000010001.` | `word_problem` | `(𝔏 (𝔏 ℤ)) → (𝔏 ℤ) → ℕ → Verdict` | is a word 1 in the group with these relators? |
| `rot_dm` | `.1000000010011.` |  | `(𝔏 ℤ) → ℕ → (𝔏 (𝔏 ℤ))` | the cyclic shifts |
| `fr_dm` | `.1000000010100.` |  | `(𝔏 ℤ) → (𝔏 ℤ) → (𝔏 ℤ)` | free reduction (σ the reduced part, last letter first) |
| `wp_dm` | `.1000000010010.` |  | `(𝔏 (𝔏 ℤ)) → (𝔏 (𝔏 ℤ)) → (𝔏 (𝔏 ℤ)) → ℕ → Verdict` | φ the words to be continued, σ those done |
| `wm_dm` | `.1000000010101.` |  | `(𝔏 (𝔏 ℤ)) → (𝔏 (𝔏 ℤ)) → (𝔏 (𝔏 ℤ))` | shorter words first |
| `win_dm` | `.1000000010111.` |  | `(𝔏 (𝔏 ℤ)) → (𝔏 ℤ) → (𝔏 (𝔏 ℤ))` | a relator inserted at every place |
| `limit_with` | `.1000000011000.` | `limit_with` | `(ℕ → ℝ) → (ℕ → ℕ) → ℝ` |  |

### Algebraic structures, axiom systems, modelhood (docs/spec Definitions 14.18, 14.19, Axiom A27), certificates and (`lib/model.imo`)

| spec | bin | human | class | meaning |
|:--:|:--|:--|:--|:--|
| `structure` | `.1000000011010.` | `structure` | `(𝔎 α) → (Set α) → (𝔏 (𝔓 𝕊 α)) → (𝔏 (𝔓 𝕊 (α → α))) → (𝔏 (𝔓 𝕊 (α → α → α))) → (Structure α)` | a structure on a finite set: its constants, its operations with one and with two arguments |
| `tb_md` | `.1000110101110.` |  | `(𝔎 α) → (𝔏 α) → (α → β) → α → β` | the table of a function on the elements of a finite carrier: every value is computed at most once |
| `tr_md` | `.1000110110000.` |  | `(𝔏 (𝔓 𝔇 α)) → (𝔓 (𝔏 α) γ)` | a tree by the digits of the codes: the value at the root, the branch of the digit 1, the branch of 0 |
| `structure_within` | `.1000000011100.` | `structure_within` | `(𝔎 α) → (Dset α) → ℕ → (𝔏 (𝔓 𝕊 α)) → (𝔏 (𝔓 𝕊 (α → α))) → (𝔏 (𝔓 𝕊 (α → α → α))) → (Structure α)` | a structure on a definition set, whose elements are searched up to a budget |
| `sc_md` | `.1000000011011.` |  | `(𝔎 α) → (Structure α) → (Structure α)` | the carrier contains the constants and is closed under the operations |
| `with_relations` | `.1000000100010.` | `with_relations` | `(𝔎 α) → (Structure α) → (𝔏 (𝔓 𝕊 (α → α → Verdict))) → (Structure α)` | the same structure with relations under names |
| `ring_structure` | `.1000000100011.` | `ring_structure` | `(𝔎 α) → (𝕽 α) → (Set α) → (Structure α)` | the operations of a ring class on a finite set of its elements: zero, one, neg, add, mul |
| `zmod_elements` | `.1000000100100.` | `zmod_elements` | `(𝔎 α) → (Set (Zmod α))` | the elements of the declared class Zmod(n) |
| `gf_elements` | `.1000000100101.` | `gf_elements` | `(𝔎 α) → (𝔎 β) → (Set (GF α β))` | the elements of the declared class GF(p, m) |
| `tp_md` | `.1000000100110.` |  | `(𝔏 α) → (𝔏 β) → (𝔏 (𝔏 α))` | all tuples of elements of the first list, as long as the second |
| `axiom_system` | `.1000000101000.` | `axiom_system` | `𝕊 → (𝔏 𝕊) → (𝔏 𝕊) → Axioms` | axioms in the notation of the theories (lib/theory.imo):  x * (y * z) = (x * y) * z,  forall x . exists y . x * y = e |
| `extend_axioms` | `.1000000101001.` | `extend_axioms` | `𝕊 → Axioms → (𝔏 𝕊) → (𝔏 𝕊) → Axioms` | a system with more symbols and axioms |
| `axiom_texts` | `.1000000101010.` | `axiom_texts` | `Axioms → (𝔏 𝕊)` | the texts of the axioms |
| `monoid_axioms` | `.1000000101011.` | `monoid_axioms` | `Axioms` |  |
| `group_axioms` | `.1000000101100.` | `group_axioms` | `Axioms` | op, e, inv |
| `abelian_group_axioms` | `.1000000101101.` | `abelian_group_axioms` | `Axioms` |  |
| `ring_axioms` | `.1000000101110.` | `ring_axioms` | `Axioms` | add, zero, neg, mul, one |
| `commutative_ring_axioms` | `.1000000101111.` | `commutative_ring_axioms` | `Axioms` |  |
| `field_axioms` | `.1000000110000.` | `field_axioms` | `Axioms` |  |
| `order_axioms` | `.1000000110001.` | `order_axioms` | `Axioms` | a total order le |
| `lattice_axioms` | `.1000000110010.` | `lattice_axioms` | `Axioms` | join, meet |
| `lk_md` | `.1000000110101.` |  | `𝕊 → (𝔏 (𝔓 𝕊 α)) → (α → β) → β → β` | the value under a name, or a default |
| `vr_md` | `.1000110101101.` |  | `ℕ → (𝔏 ℕ) → (𝔏 α) → α` | the value of a variable: its place among the bound ones is found once |
| `al_md` | `.1000000111100.` |  | `(Structure α) → (α → Verdict) → Verdict` | for all elements of the carrier: T only when they are all known |
| `fv_md` | `.1000000111110.` |  | `(𝔏 ℕ) → Term → (𝔏 ℕ)` | the free variables, given the bound ones |
| `models` | `.1000001000001.` | `models` | `(𝔎 α) → (Structure α) → Axioms → Verdict` | is the structure a model of the axioms?  (T on a carrier that is known completely, F with a counterexample, else U) |
| `models_as` | `.1000001000010.` | `models_as` | `(𝔎 α) → (Structure α) → Axioms → (𝔏 (𝔓 𝕊 𝕊)) → Verdict` | … with other names: the pairs (symbol of the axioms, symbol of the structure) |
| `counterexamples` | `.1000001000011.` | `counterexamples` | `(𝔎 α) → (Structure α) → Axioms → (𝔏 (𝔓 𝕊 (𝔏 α)))` | the axioms that fail, once for each assignment that refutes them: the values of the variables in the order of their occurrence |
| `certify_structure` | `.1000001000100.` | `certify_structure` | `(𝔎 α) → (Structure α) → Axioms → (Structure α)` | the structure with these laws: certified when they are checked on all elements, uncertified when they are not refuted; a counterexample is a failure |
| `proof_system` | `.1000001000110.` | `proof_system` | `𝕊 → (α → Code → 𝔹) → (ProofSystem α)` |  |
| `theorem` | `.1000001001000.` | `theorem` | `(𝔎 α) → (ProofSystem α) → α → Code → (Theorem α)` | a statement registered with its certificate: the checker runs, and a certificate that is rejected is a failure |
| `theorem_statement` | `.1000001001010.` | `theorem_statement` | `(Theorem α) → α` | the statement of a registered theorem |
| `trust_base` | `.1000001001011.` | `trust_base` | `(𝔏 (Theorem α)) → (𝔏 𝕊)` | the names of the proof systems on which a list of theorems rests |
| `proved` | `.1000001001100.` | `proved` | `(𝔎 α) → (𝔏 (Theorem α)) → α → Verdict` | T when the statement is registered among these theorems, else U |

### The decision core (docs/spec Definition 15.23, Proposition 15.24, Axiom A30), the statement quantifiers and the (`lib/decide.imo`)

| spec | bin | human | class | meaning |
|:--:|:--|:--|:--|:--|
| `∀Ω` | `.110100101010.` |  | `α → Ω → Ω` | (∀Ω x φ): φ for every x of its domain; x is a symbol, which ∀Ω binds as setb does |
| `truthⱽ` | `.1000001001101.` |  | `Ω → Verdict` | the verdict of a statement: true, false, or undetermined when it is neither (canonical coercion Ω → Verdict) |
| `propⱽ` | `.1000100000010.` |  | `Verdict → Ω` | a decided verdict as a statement, true or false; an undetermined one has no statement (canonical coercion Verdict → Ω) |
| `writtenⱽ` | `.1000111001101.` |  | `Verdict → 𝔔 → 𝔔` | the same with the code of the term that has this verdict: an undetermined one is the statement that is written there |
| `decideⱽ` | `.1000100000011.` |  | `Verdict → 𝔹` | 𝔹 is the subclass {𝐓, 𝐅} of the verdicts: an undetermined verdict is not in it (canonical coercion Verdict → 𝔹) |
| `refineᶜ` | `.1000100000100.` |  | `Ω → Verdict → Ω` | a statement without parameters, decided by its normal form, or else by the verdict of its evaluation |
| `∀ᴸ` | `.1000100000101.` | `forall` | `(α → Ω) → (𝔏 α) → Ω` | a statement for every element of a list |
| `∃ᴸ` | `.1000100000110.` | `exists` | `(α → Ω) → (𝔏 α) → Ω` | … for some element |
| `ᶜ∀Ω` | `.1000001001110.` |  | `𝔇` | their codes in doc 1 |
| `no_dc` | `.1000001010010.` |  | `𝔔 → 𝔔` | the negation of an opaque statement |
| `op_dc` | `.1000001010011.` |  | `α → 𝔹` | is the literal opaque? |
| `nl_dc` | `.1000001010100.` |  | `α → α` | the negation of a literal |
| `eqp_dc` | `.1000001010101.` |  | `α → α → 𝔹` | the same polynomial |
| `eql_dc` | `.1000001010110.` |  | `α → α → 𝔹` | the same literal |
| `add_dc` | `.1000001011000.` |  | `(𝔏 α) → (𝔏 α) → (𝔏 α)` | the literals of both lists, each once |
| `dnf_dc` | `.1000001011001.` |  | `((𝔏 α) → 𝔹) → α → (𝔏 (𝔏 α))` | the disjunctive normal form without the alternatives that ζ refutes |
| `fml_dc` | `.1000001011010.` |  | `(𝔏 α) → α` | an alternative as a formula |
| `cf_dc` | `.1000001011100.` |  | `(𝔏 ℕ) → α → ℚ[i]` | the coefficient of a monomial |
| `el_dc` | `.1000001011110.` |  | `(𝔏 ℕ) → (𝔏 α) → (𝔏 α)` | eliminate a monomial from the rows |
| `del_dc` | `.1000001100000.` |  | `(𝔏 α) → (𝔏 α) → (𝔏 α)` | the rows without the first one of the list ε |
| `up_dc` | `.1000001011111.` |  | `(𝔏 ℕ) → (𝔏 α) → (𝔏 α) → (𝔏 α) → (𝔏 α)` | each upper bound with each lower bound |
| `ok_dc` | `.1000001100001.` |  | `α → 𝔹` | does a row without a variable hold? |
| `fs_dc` | `.1000001100010.` |  | `(𝔏 α) → 𝔹` | can all the rows hold together? |
| `nr_dc` | `.1000001100011.` |  | `α → α` | a row with the first coefficient 1, or −1 for an inequality |
| `rl_dc` | `.1000001100100.` |  | `(𝔏 𝔹) → α → 𝔹` | an atom about real numbers with real coefficients |
| `bad_dc` | `.1000001100110.` |  | `ℕ → (𝔏 α) → (𝔏 α) → 𝔹` | the alternative cannot hold |
| `lz_dc` | `.1000101101000.` |  | `(𝔏 α) → (𝔏 α) → 𝔹` | the equations ξ and the disequations η have no common solution, seen from the elimination of the monomials |
| `clash_dc` | `.1000001100111.` |  | `(𝔏 α) → 𝔹` | an opaque statement and its negation |
| `linear_dc` | `.1000001101001.` |  | `(𝔏 α) → (𝔏 α) → 𝔹` | all atoms are linear, over ℚ and ℝ |
| `lits_dc` | `.1000001101010.` |  | `α → (𝔏 α)` | the literals of a formula |
| `imp_dc` | `.1000001101100.` |  | `((𝔏 α) → 𝔹) → (𝔏 α) → (𝔏 α) → 𝔹` | the first alternative implies the second |
| `sub_dc` | `.1000001101110.` |  | `(𝔏 α) → (𝔏 α) → 𝔹` | every literal of the second list is in the first: the first alternative implies the second |
| `cons_dc` | `.1000001101111.` |  | `(𝔏 α) → (𝔏 α) → (𝔏 (𝔏 α))` | the consensus of two alternatives that clash in exactly one literal |
| `pl_dc` | `.1000001110010.` |  | `(𝔏 (𝔓 𝔇 𝔔)) → 𝔔 → ℕ` | the place of the parameter of a literal in the order of the declarations |
| `var_dc` | `.1000001110100.` |  | `(𝔏 (𝔓 𝔇 𝔔)) → 𝔔 → (𝔏 (𝔓 𝔇 ℚ[i]))` | the numeric free parameters of a statement |
| `fm_dc` | `.1000001110101.` |  | `(𝔏 (𝔓 𝔇 𝔔)) → 𝔔 → (𝔓 (𝔏 α) α)` | (variable records, formula) |
| `bl_dc` | `.1000001110111.` |  | `(𝔏 (𝔓 𝔇 𝔔)) → 𝔔 → 𝔹` | a parameter of the class 𝔹, or its negation |
| `qe_dc` | `.110100110001.` |  | `(𝔏 (𝔓 𝔇 𝔔)) → 𝔔 → 𝔔` | the statement with its quantifiers eliminated, the inner ones first; one that is not decided stays |
| `nt_dc` | `.1000001111101.` |  | `𝔹 → 𝔔 → 𝔔` | the negation when the flag is set |
| `qx_dc` | `.1000001111000.` |  | `(𝔏 (𝔓 𝔇 𝔔)) → 𝔹 → 𝔇 → 𝔔 → 𝔔` | ∃ κ. ξ, or ∀ κ. ξ = ¬ ∃ κ. ¬ ξ when β = ⊤ |
| `qs_dc` | `.1000001111110.` |  | `(𝔏 (𝔓 𝔇 𝔔)) → 𝔇 → ℚ[i] → 𝔔 → 𝔔 → (𝔓 𝔹 𝔔)` | (⊤, ∃ κ. ψ without the quantifier), or (⊥, _); ψ is the normal form of ξ, and the domain is not empty |
| `fa_dc` | `.1000100001010.` |  | `(𝔏 (𝔓 𝔇 𝔔)) → 𝔇 → ℚ[i] → (𝔏 α) → (𝔏 𝔔) → (𝔏 α) → (𝔓 𝔹 𝔔)` | ∃ κ of one alternative |
| `sb_dc` | `.1000100001100.` |  | `𝔇 → 𝔔 → 𝔔 → 𝔔` | the statement at the value τ of κ |
| `pu_dc` | `.1000100001111.` |  | `(𝔏 (𝔓 𝔇 𝔔)) → 𝔇 → 𝔔 → 𝔹` | κ is the only parameter |
| `pe_dc` | `.1000100001011.` |  | `(𝔏 (𝔓 𝔇 𝔔)) → 𝔇 → ℚ[i] → (𝔏 α) → α → 𝔹` | the literal says κ = t, and t is in the domain of κ |
| `sl_dc` | `.1000100010001.` |  | `ℕ → α → α` | the polynomial t of  c x_j − c t |
| `pt_of_dc` | `.1000100001101.` |  | `(𝔏 𝔔) → ℕ → α → 𝔔` | … written as a term |
| `td_dc` | `.1000100010000.` |  | `(𝔏 (𝔓 𝔇 𝔔)) → ℚ[i] → (𝔏 α) → α → 𝔹` | is the value of a polynomial in the domain δ, whatever the values of its variables are? |
| `cd_dc` | `.1000100010010.` |  | `ℚ[i] → ℚ[i] → 𝔹` | is the coefficient in the domain? |
| `dl_dc` | `.1000100010011.` |  | `ℚ[i] → ℚ[i] → 𝔹` | is the domain η a part of the domain δ? |
| `rg_dc` | `.1000100001110.` |  | `(𝔏 (𝔓 𝔇 𝔔)) → 𝔇 → ℚ[i] → 𝔔 → (𝔓 𝔹 (𝔏 𝔔))` | (⊤, the values of κ with the statement ξ in normal form), or (⊥, _) |
| `bd_dc` | `.1000100010101.` |  | `𝔇 → 𝔔 → (𝔏 (𝔓 ℕ ℚ[i]))` | the bounds  a ⩽ κ  (0, a) and  κ ⩽ b  (1, b) of a conjunction; (2, _) for anything else |
| `nu_dc` | `.1000100010110.` |  | `𝔔 → 𝔹` | a numeral? |
| `domv_dc` | `.1000100010111.` |  | `𝔔 → ℚ[i]` | its value |
| `iv_dc` | `.1000100010100.` |  | `ℚ[i] → (𝔏 (𝔓 ℕ ℚ[i])) → (𝔓 𝔹 (𝔏 𝔔))` | the integers between the bounds, when they are at most 1000 |
| `ix_dc` | `.1000010000010.` |  | `𝔇 → (𝔏 α) → ℕ` | the place of the parameter κ among the variables |
| `ti_dc` | `.1000110001010.` |  | `ℚ[i] → ℕ → ℕ → (𝔏 α) → (𝔏 α)` | an alternative without strict bounds for κ, and with 0 ⩽ κ over ℕ |
| `sy_dc` | `.1000010000011.` |  | `𝔇 → 𝔔 → 𝔹` | does the symbol occur? |
| `us_dc` | `.1000010000100.` |  | `ℕ → α → 𝔹` | does the variable j occur in the literal? |
| `spl_dc` | `.1000010000001.` |  | `ℕ → (𝔏 α) → (𝔏 (𝔏 α))` | x ≠ t as x < t or x > t |
| `fme_dc` | `.1000010000000.` |  | `ℕ → ℕ → (𝔏 α) → α` | ∃ x_j of an alternative, as a formula |
| `oq_dc` | `.1000111001100.` |  | `(𝔏 α) → 𝔹` | only opaque literals, at least one |
| `alternatives` | `.1000010000110.` | `alternatives` | `Ω → (𝔏 Ω)` | the alternatives of a statement: [] when it is false, [true] when it is valid |
| `verdict_pair` | `.1000010001000.` | `verdict_pair` | `Ω → (𝔓 Verdict Verdict)` | (true at every instance?, true at some instance?), as far as it is known with the first instances, as many as --n says |
| `verdict_pair_at` | `.1000010001001.` | `verdict_pair_at` | `Ω → ℕ → (𝔓 Verdict Verdict)` | … with this number of instances |
| `pair_dc` | `.1000010001010.` |  | `(𝔏 (𝔓 𝔇 𝔔)) → 𝔔 → (𝔓 Verdict Verdict)` | the compiler writes (pair_dc ε⌜⌝) for verdict_pair and (pairn_dc ε⌜⌝) for verdict_pair_at |
| `kn_dc` | `.1000100011011.` |  | `(𝔏 (𝔓 𝔇 𝔔)) → (𝔏 (𝔓 𝔇 ℚ[i])) → 𝔔 → 𝔔 → 𝔔 → 𝔹` | true at some but not at all values, by the rules alone; χ: the labels of the parameters |
| `is_dc` | `.1000100011101.` |  | `(𝔏 (𝔓 𝔇 𝔔)) → ℕ → (𝔏 (𝔓 𝔇 (𝔓 𝔹 (𝔏 𝔔)))) → 𝔔 → (𝔓 Verdict Verdict)` | by the first ν instances, or by all of them when they are finitely many |
| `pt_dc` | `.1000010001100.` |  | `(𝔏 (𝔓 𝔇 𝔔)) → 𝔔 → 𝔹` | finitely many points of ℝ or ℂ: x == a or x == b …, no a mentions a parameter |
| `in_dc` | `.1000010001101.` |  | `𝔹 → (𝔏 𝔔) → (𝔓 Verdict Verdict)` | from the verdicts of the instances; κ: these are all instances |
| `dg_dc` | `.1000010010000.` |  | `(𝔏 α) → (𝔏 β) → (𝔏 (𝔓 α β))` | all pairs of two lists, finite or not, by the sum of the places |
| `vl_dc` | `.1000010001111.` |  | `ℚ[i] → (𝔏 𝔔)` | the values of a domain |
| `roots_between` | `.1000010010110.` | `roots_between` | `(𝔏 ℚ) → ℚ → ℚ → ℕ` |  |

### Statements about the values of every class (docs/spec Definitions 13.2, 13.3, 13.5, 13.8; Axiom A13 (b)). (`lib/ground.imo`)

| spec | bin | human | class | meaning |
|:--:|:--|:--|:--|:--|
| `datum` | `.1000100100001.` | `datum` | `(𝔎 α) → ℤ[i] → α` | the value of a class with this code (in a statement: a literal) |
| `known` | `.1000101101001.` | `known` | `α → β → β` | in a statement: a closed value that is no number and no literal (a function, a record, a set), with the term that names it |
| `named` | `.1000110010011.` | `named` | `ℝ[i] → β → β` | in a statement: a real or complex number that is given only by a name, a stream, with the term that names it |
| `native` | `.1000100100010.` | `native` | `α → β → β` | in the table of definitions: a definition with its evaluator |
| `dn_gd` | `.1000100100100.` |  | `(𝔎 α) → ℚ[i] → 𝔔` | the literal with this code |
| `dt_gd` | `.1000100100101.` |  | `(𝔎 α) → α → 𝔔` | a value as a literal |
| `kd_gd` | `.1000110000110.` |  | `𝔔 → 𝔹` | a literal or a known value |
| `kn_gd` | `.1000101101011.` |  | `α → 𝔔 → 𝔔` | a known value with the code of its term |
| `hv_gd` | `.1000101011011.` |  | `𝔔 → 𝔹` | (datum R) or (known v): a head with a leaf that is no number |
| `nv_gd` | `.1000110001111.` |  | `𝔔 → (𝔓 𝔹 α)` | (⊤, the name), for a named number |
| `cq_gd` | `.1000110011000.` |  | `𝔔 → 𝔔 → 𝔔` | a statement ξ that comes from the variable κ: its named numbers are not those of the statement around it, so κ joins their terms |
| `oc_gd` | `.1000110011001.` |  | `𝔇 → 𝔔 → 𝔹` | does the symbol κ occur? |
| `lf_gd` | `.1000101011100.` |  | `𝔔 → 𝔹` | a literal or a known value |
| `tb_gd` | `.1000101101100.` |  | `𝔹 → 𝔔` | a truth value |
| `eqc_gd` | `.1000101101101.` |  | `(𝔎 α) → 𝔔 → 𝔔 → 𝔔 → 𝔔 → 𝔔` | equality in a class: of the codes, when the class is faithful; else the opaque statement (σ R ξ η) |
| `en₂_gd` | `.1000101101110.` |  | `(𝔏 𝔔) → 𝔔` | the set {a, b, …} of these elements |
| `es_gd` | `.1000101101111.` |  | `(𝔎 α) → (Set α) → 𝔔` | a finite set as a set term |
| `ds_gd` | `.1000101111001.` |  | `(𝔎 α) → (Dset α) → 𝔔 → 𝔔` | a definition set as a set term: its elements when they are known, else η |
| `pr_gd` | `.1000101110100.` |  | `(𝔎 α) → 𝔹 → ℚ[i] → 𝕊` | the text of a literal, for the host |
| `dv_gd` | `.1000100100111.` |  | `𝔔 → ℚ[i]` | the number of a literal |
| `lv_gd` | `.1000100101000.` |  | `𝔔 → α` | the value of a leaf |
| `en_gd` | `.1000100101001.` |  | `(𝔏 (𝔓 𝔇 𝔔)) → 𝔇 → (𝔏 𝔔)` | the arguments of 𝔲, or [] for a symbol that is not a free parameter |
| `isb_gd` | `.1000100101010.` |  | `(𝔏 (𝔓 𝔇 𝔔)) → 𝔔 → 𝔹` | a free parameter over a class that is not a number class? |
| `rc_gd` | `.1000100100000.` |  | `(𝔏 (𝔓 𝔇 𝔔)) → 𝔇 → (𝔎 α)` | its record, and the number of the values (0: not known to be finite) |
| `gu_gd` | `.1000100101100.` |  | `(𝔏 (𝔓 𝔇 𝔔)) → 𝔇 → (𝔏 𝔔)` | the set of its label, when it has one |
| `nat_gd` | `.1000100101101.` |  | `(𝔏 ((𝔏 (𝔓 𝔇 𝔔)) → 𝔔 → (𝔓 𝔹 α))) → (α → (𝔓 𝔹 𝔔)) → β → 𝔔 → 𝔔` | the entry of a function with the definition η, or (𝔮ˢ ᶜnative) when it has none to unfold |
| `ar_gd` | `.1000100101111.` |  | `(𝔏 ((𝔏 (𝔓 𝔇 𝔔)) → 𝔔 → (𝔓 𝔹 α))) → (α → (𝔓 𝔹 𝔔)) → β → (𝔏 (𝔓 𝔇 𝔔)) → (𝔏 𝔔) → (𝔓 𝔹 𝔔)` | one reader of ν for each argument |
| `rw_gd` | `.1000110110011.` |  | `(𝔏 (𝔓 𝔇 𝔔)) → 𝔔 → (𝔓 𝔹 Verdict)` | a verdict: that of a closed statement; undetermined when the statement is not decided |
| `rs_gd` | `.1000110110100.` |  | `(𝔏 (𝔓 𝔇 𝔔)) → 𝔔 → (𝔓 𝔹 Ω)` | a statement: its code |
| `rf_gd` | `.1000110110101.` |  | `(α → (𝔓 𝔹 𝔔)) → ((𝔏 (𝔓 𝔇 𝔔)) → 𝔔 → (𝔓 𝔹 β)) → (𝔏 (𝔓 𝔇 𝔔)) → 𝔔 → (𝔓 𝔹 (α → β))` | a function: the writer of its argument, the reader of its value |
| `fw_gd` | `.1000110110111.` |  | `(α → (𝔓 𝔹 𝔔)) → α → 𝔔` | a value as a term: a number or a literal, else a known value |
| `wk_gd` | `.1000110111000.` |  | `α → (𝔓 𝔹 𝔔)` | the writer of a class whose values are neither numbers nor literals |
| `rl_gd` | `.1000100110101.` |  | `((𝔏 (𝔓 𝔇 𝔔)) → 𝔔 → (𝔓 𝔹 α)) → (𝔏 (𝔓 𝔇 𝔔)) → 𝔔 → (𝔓 𝔹 (𝔏 α))` | a list, with the reader of its elements |
| `rp_gd` | `.1000110111001.` |  | `((𝔏 (𝔓 𝔇 𝔔)) → 𝔔 → (𝔓 𝔹 α)) → ((𝔏 (𝔓 𝔇 𝔔)) → 𝔔 → (𝔓 𝔹 β)) → (𝔏 (𝔓 𝔇 𝔔)) → 𝔔 → (𝔓 𝔹 (𝔓 α β))` | a pair |
| `lst_gd` | `.1000101010111.` |  | `(𝔏 𝔇)` | the symbols of statements: the connectives and the relations |
| `lkn_gd` | `.1000101011000.` |  | `(𝔏 𝔇)` | the symbols that have a value without an evaluator |
| `ok_gd` | `.1000101010110.` |  | `(𝔏 (𝔓 𝔇 𝔔)) → 𝔔 → 𝔹` | has every symbol of a function's body a value?  (the symbol of a quantifier names its bound variable) |
| `wn_gd` | `.1000100110110.` |  | `ℚ[i] → (𝔓 𝔹 𝔔)` | write a number |
| `wb_gd` | `.1000100110111.` |  | `𝔹 → (𝔓 𝔹 𝔔)` | … a truth value |
| `wv_gd` | `.1000100111000.` |  | `Verdict → (𝔓 𝔹 𝔔)` | … a verdict that is not undetermined |
| `wd_gd` | `.1000100111001.` |  | `(𝔎 α) → α → (𝔓 𝔹 𝔔)` | … a value of a class of codes |
| `wp_gd` | `.1000101011001.` |  | `(α → (𝔓 𝔹 𝔔)) → (β → (𝔓 𝔹 𝔔)) → (𝔓 α β) → (𝔓 𝔹 𝔔)` | … a pair |
| `wl_gd` | `.1000100111011.` |  | `(α → (𝔓 𝔹 𝔔)) → (𝔏 α) → (𝔓 𝔹 𝔔)` | … a list |
| `isn_gd` | `.1000011111011.` |  | `𝔔 → 𝔹` | an entry with an evaluator? |
| `cr_gd` | `.1000101110111.` |  | `(𝔏 (𝔓 𝔇 𝔔)) → 𝔔 → 𝔔` | a relation between two closed terms, decided when it can be |
| `op_gd` | `.1000101111000.` |  | `𝔇 → 𝔔 → 𝔔 → (𝔏 𝔔)` | the opposite of the relation κ of ξ and η: [it], or [] when κ is no relation of numbers |
| `as_gd` | `.1000101011010.` |  | `(𝔏 (𝔓 𝔇 𝔔)) → 𝔔 → 𝔔 → 𝔔` | β, as a literal when α is one: the two sides of an equality have one class |
| `at_gd` | `.1000111000010.` |  | `(𝔎 Verdict) → (𝔓 𝔹 Verdict) → 𝔔 → 𝔔` | a decided statement as a literal of the class Verdict |
| `vk_gd` | `.1000111000001.` |  | `(𝔎 α) → 𝔹` | the record of the class Verdict? |
| `vp_gd` | `.1000111000101.` |  | `(𝔏 (𝔓 𝔇 𝔔)) → 𝔔 → 𝔹` | a parameter over the class Verdict? |
| `vt_gd` | `.1000111000110.` |  | `(𝔏 (𝔓 𝔇 𝔔)) → 𝔔 → 𝔇 → 𝔔` | this parameter is the verdict with the code ζ |
| `vq_gd` | `.1000111000100.` |  | `(𝔏 (𝔓 𝔇 𝔔)) → 𝔔 → 𝔔 → (𝔔 → 𝔔) → 𝔔 → 𝔔` | ω of the statement α == β when it is about verdicts, else ξ |
| `vc_gd` | `.1000111001001.` |  | `𝔇 → 𝔔 → 𝔔` | a statement is the verdict with the code ζ |
| `vu_gd` | `.1000111001010.` |  | `(𝔏 (𝔓 𝔇 𝔔)) → 𝔔 → 𝔔 → 𝔔` | a parameter is the verdict of a statement |
| `vl_gd` | `.1000111001000.` |  | `𝔔 → 𝔹` | a literal of the class Verdict? |
| `vf_gd` | `.1000111000111.` |  | `(𝔏 (𝔓 𝔇 𝔔)) → 𝔔 → 𝔹` | a statement: a truth value, a connective, a relation, a quantifier, or a parameter over the truth values |
| `hs_gd` | `.1000111001011.` |  | `𝔔 → 𝔹` | a symbol?  symᶜ answers ᶜ¬ for every other code |
| `ec_gd` | `.1000101000011.` |  | `(𝔏 (𝔓 𝔇 𝔔)) → 𝔔 → 𝔇 → (𝔏 𝔔) → 𝔔` | a function at evaluated arguments |
| `ei_gd` | `.1000100111110.` |  | `(𝔏 (𝔓 𝔇 𝔔)) → 𝔔 → (𝔏 𝔔) → 𝔔` | a conditional |
| `nt_gd` | `.1000101000001.` |  | `𝔔 → 𝔔` | the connectives, computed when an operand is known |
| `fi_gd` | `.1000101000110.` |  | `𝔔 → (𝔓 𝔹 (𝔓 𝔔 (𝔓 𝔔 𝔔)))` | the first conditional in a term: (⊤, (its condition, (the term with the one branch, with the other))) |
| `gd_gd` | `.1000100011010.` |  | `(𝔏 (𝔓 𝔇 𝔔)) → 𝔔 → 𝔔` | both; most statements have neither an evaluator nor a conditional |
| `mb_gd` | `.1000110000111.` |  | `(𝔎 α) → 𝔔 → (Set α) → 𝔔` | is a term an element of a known finite set: it is one of its elements |
| `nu_gd` | `.1000110001000.` |  | `(𝔎 α) → 𝔹` | the record of a number class? |
| `px_gd` | `.1000110000011.` |  | `(𝔏 (𝔓 𝔇 𝔔)) → 𝔔 → (𝔏 𝔔)` | an alternative with a condition x == a or x == b …: one alternative for each of these values |
| `fx_gd` | `.1000101110110.` |  | `(𝔏 (𝔓 𝔇 𝔔)) → 𝔔 → 𝔹` | x == t with a parameter x and a closed t |
| `el_gd` | `.1000100011111.` |  | `(𝔎 α) → (𝔏 𝔔)` | the values of a class as literals |
| `nfe_gd` | `.1000100000001.` |  | `(𝔏 (𝔓 𝔇 𝔔)) → 𝔔 → 𝔔` | the normal form without the labels |
| `dr_gd` | `.1000101001101.` |  | `(𝔏 (𝔓 𝔇 𝔔)) → 𝔇 → (𝔏 α) → (𝔏 α) → (𝔓 𝔹 𝔔)` | one alternative |
| `sat_gd` | `.1000101001111.` |  | `(𝔏 (𝔓 𝔇 𝔔)) → 𝔔 → 𝔔 → 𝔹` | can ξ hold together with χ (as far as it is known)? |
| `cj_gd` | `.1000101010001.` |  | `𝔔 → (𝔏 𝔔)` | the conjuncts |
| `rx_gd` | `.1000101010000.` |  | `(𝔏 (𝔓 𝔇 𝔔)) → 𝔔 → (𝔏 𝔔) → (𝔏 𝔔) → (𝔏 𝔔)` | without the conjuncts that χ and the others imply |
| `ka_gd` | `.1000111010010.` |  | `(𝔏 (𝔓 𝔇 𝔔)) → 𝔔 → (𝔏 (𝔓 ℤ (𝔓 𝔹 ℚ[i])))` | of one condition |
| `ix_gd` | `.1000111010101.` |  | `(𝔏 (𝔓 𝔇 𝔔)) → 𝔔 → (𝔏 ℤ)` | the place of a parameter; a variable that a quantifier binds stands in front of all of them |
| `ck_gd` | `.1000111010000.` |  | `(𝔏 (𝔓 ℤ (𝔓 𝔹 ℚ[i]))) → (𝔏 (𝔓 ℤ (𝔓 𝔹 ℚ[i]))) → 𝔒` | a key that ends comes last |
| `sq_gd` | `.1000111011001.` |  | `ℚ → ℚ` | √θ, from below, within 2⁻³⁰ |

### The level structure (docs/spec Definitions 5.7, 5.9, Theorem 5.8, Axiom A9) and the comparison of definition sets (`lib/level.imo`)

| spec | bin | human | class | meaning |
|:--:|:--|:--|:--|:--|
| `program_zero` | `.1000010011000.` | `program_zero` | `Code` |  |
| `program_succ` | `.1000010011001.` | `program_succ` | `Code` |  |
| `program_argument` | `.1000010011010.` | `program_argument` | `Code` |  |
| `program_first` | `.1000010011011.` | `program_first` | `Code` |  |
| `program_second` | `.1000010011100.` | `program_second` | `Code` |  |
| `program_case` | `.1000010011101.` | `program_case` | `Code` |  |
| `program_less` | `.1000010011110.` | `program_less` | `Code` |  |
| `program_cons` | `.1000010011111.` | `program_cons` | `Code` |  |
| `program_length` | `.1000010100000.` | `program_length` | `Code` |  |
| `program_nth` | `.1000010100001.` | `program_nth` | `Code` |  |
| `program_pair` | `.1000010100010.` | `program_pair` | `Code → Code → Code` |  |
| `program_compose` | `.1000010100011.` | `program_compose` | `Code → Code → Code` | first the second program, then the first |
| `program_recursion` | `.1000010100100.` | `program_recursion` | `Code → Code` | course-of-values recursion on the positions |
| `program_block_recursion` | `.1000010100101.` | `program_block_recursion` | `Code → Code` | … on the blocks of a code (the parts of a structured value) |
| `program_universal` | `.1000010100110.` | `program_universal` | `ℕ → Code` | U_k as a program |
| `is_program` | `.1000010100111.` | `is_program` | `ℕ → Code → 𝔹` | Prog_n: is the code a program of level n? |
| `program_level` | `.1000010101001.` | `program_level` | `Code → ℕ` | the least level of a program; a failure when the code is not a program |
| `universal` | `.1000010101011.` | `universal` | `ℕ → Code → Code → Code` | U_n(e, x): the value of the program e at x, and 0 when e is not a program of level n (Lv3) |
| `ph_lv` | `.1000010101101.` |  | `𝔇 → 𝔇 → 𝔇` | φ_e: the program is read once |
| `rc_lv` | `.1000010101110.` |  | `(𝔇 → 𝔇) → 𝔇 → 𝔇 → (𝔏 𝔇) → 𝔇` | the values at 0, 1, …, the last one first |
| `diagonal` | `.1000010110000.` | `diagonal` | `ℕ → Code → Code` | succ(U_n(x, x)): of level n + 1, and no program of level n denotes it (Theorem 5.8) |
| `⊆ᴰ` | `.1000010110001.` | `<=` | `(𝔎 α) → (Dset α) → (Dset α) → Verdict` | inclusion: every member of the first is a member of the second |
| `≐ᴰ` | `.1000010110010.` | `==` | `(𝔎 α) → (Dset α) → (Dset α) → Verdict` | the same members |
| `≠ᴰ` | `.1000010110011.` | `/=` | `(𝔎 α) → (Dset α) → (Dset α) → Verdict` |  |
| `≐ᶜ` | `.110100101100.` | `==` | `(Cls α) → (Cls α) → Ω` |  |
| `≠ᶜ` | `.110100101101.` | `/=` | `(Cls α) → (Cls α) → Ω` |  |
| `⊆ᶜ` | `.110100101110.` | `<=` | `(Cls α) → (Cls α) → Ω` |  |
| `ᶜ≐ᶜ` | `.1000001111001.` |  | `𝔇` | their codes in doc 1 |
| `cs_lv` | `.1000001111100.` |  | `(𝔏 (𝔓 𝔇 𝔔)) → 𝔇 → 𝔔 → 𝔔 → 𝔔 → 𝔔` | the comparison κ of the sets ξ and η, as a statement for every element; ψ is the comparison as it is written |

### Axiomatic systems (`lib/system.imo`)

| spec | bin | human | class | meaning |
|:--:|:--|:--|:--|:--|
| `relᴷ` | `.1000010111100.` |  | `(𝔎 α) → (𝔎 (Rel α))` | the values, the codes, the equality and the printer of C, under another nominal tag |
| `relative` | `.1000010111101.` | `relative` | `α → (Rel α)` | a value as a result relative to the system in force |
| `absolute` | `.1000010111110.` | `absolute` | `(Rel α) → α` | the explicit cast back: a claim about the numbers themselves, so its result is not certified |
| `rewrite` | `.1000010111111.` | `rewrite` | `Ω → Ω → Rule` | the first statement may be replaced by the second, for all values of the parameters |
| `rewrite_if` | `.1000011000000.` | `rewrite_if` | `Ω → Ω → Ω → Rule` | … when the first statement, the condition, comes out true |
| `rewrite_equation` | `.1000011000001.` | `rewrite_equation` | `Ω → Rule` | an equation l == r as a rule for terms: l becomes r |
| `axiom` | `.1000011000010.` | `axiom` | `Ω → Axiom` | a statement that the system asserts, for all values of its parameters |
| `hook` | `.1000011000111.` | `hook` | `(Ω → Ω) → Hook` | a function that brings a statement nearer to its normal form; its author vouches for it |
| `decision_hook` | `.1000011001000.` | `decision_hook` | `Hook` | the decision procedures (C1)–(C4) of Axiom A30 and the propositional normal form |
| `package` | `.1000011001001.` | `package` | `𝕊 → (𝔏 𝕊) → (𝔏 𝕊) → (𝔏 𝕊) → (𝔏 Axiom) → (𝔏 Rule) → (𝔏 Hook) → Package` | name, requires, conflicts, signature, axioms, rules, hooks |
| `rule_package` | `.1000011001010.` | `rule_package` | `𝕊 → (𝔏 Axiom) → (𝔏 Rule) → Package` | a package of axioms and rules only |
| `core_package` | `.1000011001011.` | `core_package` | `Package` |  |
| `package_name` | `.1000011001100.` | `package_name` | `Package → 𝕊` |  |
| `grounded_system` | `.1000011010001.` | `grounded_system` | `𝕊 → (𝔏 Package) → System` | its closed axioms are evaluated once, here: a false one is a failure |
| `formal_system` | `.1000011010100.` | `formal_system` | `𝕊 → (𝔏 Package) → FormalSystem` | a purely formal theory |
| `default_system` | `.1000011010101.` | `default_system` | `System` | the system in force when a program installs none |
| `packages` | `.1000011010110.` | `packages` | `System → (𝔏 Package)` |  |
| `formal_packages` | `.1000011010111.` | `formal_packages` | `FormalSystem → (𝔏 Package)` |  |
| `sup_sy` | `.1000011011000.` |  | `ℚ[i] → (𝔏 ℚ[i])` | the domains that contain a domain |
| `in_sy` | `.1000011011001.` |  | `ℚ[i] → ℚ[i] → 𝔹` | is the first domain contained in the second? |
| `nd_sy` | `.1000011011010.` |  | `ℚ[i] → ℚ[i]` | the least domain of a number |
| `jo_sy` | `.1000011011100.` |  | `ℚ[i] → ℚ[i] → ℚ[i]` | the least domain that contains both |
| `dm_sy` | `.1000011011101.` |  | `(𝔏 (𝔓 𝔇 𝔔)) → 𝔔 → ℚ[i]` | a domain that surely contains the values of a term: ℂ when nothing better is known |
| `dv_sy` | `.1000011011110.` |  | `𝔇 → 𝔔 → 𝔹` | has the term a bound variable whose binder is outside it? |
| `sb_sy` | `.1000011100001.` |  | `(𝔏 (𝔓 𝔇 𝔔)) → 𝔔 → 𝔔` | the values put in (they have no bound variable of the outside, so no index moves) |
| `tfs_sy` | `.1000011100110.` |  | `𝔔 → 𝔔` | … everywhere |
| `cq_sy` | `.1000011101000.` |  | `𝔔 → 𝔔 → 𝔒` | a fixed total order of the codes of statements |
| `cn_or` | `.1000011101001.` | `cn_or` | `𝔒 → 𝔒 → 𝔒` |  |
| `lo_sy` | `.1000011101110.` |  | `(𝔔 → 𝔔) → (𝔔 → 𝔔) → (𝔔 → (𝔏 𝔔)) → 𝔔 → 𝔔` | the ground hook, then the rules, as long as one applies; then the canonical form, and again if a rule applies to it |

### Cauchy names (`lib/cauchy.imo`)

| spec | bin | human | class | meaning |
|:--:|:--|:--|:--|:--|
| `far_cy` | `.1000011110011.` |  | `ℝ[i] → ℝ[i] → ℚ → ℕ → 𝔹` | |r(m) − s(m)| > κ · 2⁻ᵐ, on the squares |
| `any_cy` | `.1000011110100.` |  | `(ℕ → 𝔹) → ℕ → 𝔹` | does it hold for some m ≤ β? |
| `cauchy_modulus` | `.1000011110101.` | `cauchy_modulus` | `ℝ[i] → ℕ → Verdict` | the modulus guard: false when two of the elements up to β break it, else undetermined |
| `cauchy_name` | `.1000011110110.` | `cauchy_name` | `ℝ[i] → ℕ → ℝ[i]` | a stream registered as a Cauchy name: a failure when the modulus guard is refuted, else the stream, uncertified |
| `cauchy_equal` | `.1000011110111.` | `cauchy_equal` | `ℝ[i] → ℝ[i] → ℕ → Verdict` | F when |r(m) − s(m)| > 2¹⁻ᵐ for some m ≤ β: the numbers differ; else undetermined, never T |
| `cauchy_less` | `.1000011111000.` | `cauchy_less` | `ℝ → ℝ → ℕ → Verdict` | T when s(m) − r(m) > 2¹⁻ᵐ for some m ≤ β: x < y; else undetermined |
| `cauchy_at_most` | `.1000011111001.` | `cauchy_at_most` | `ℝ → ℝ → ℕ → Verdict` | F when y < x is seen, else undetermined |

### Internal helpers (trusted, not meant to be called directly)

| spec | bin | human | class | meaning |
|:--:|:--|:--|:--|:--|
| `⊼` | `.100001.` |  | `𝔹 → 𝔹 → 𝔹 → 𝔹` | majority of three (carry bit) |
| `⌕` | `.110100.` |  | `𝔇 → (𝔏 (𝔓 ℚ[i] ℚ[i])) → 𝔇` | table lookup used by the carry rule |
| `κ` | `.110101.` |  | `(𝔏 (𝔓 ℚ[i] ℚ[i]))` | carry table: tail ↦ tail + 110 |
| `⊞ᶜ` | `.110110.` |  | `𝔇 → 𝔇 → 𝔇 → 𝔇` | serial adder with a numeral as carry |
| `⩾ᶻ′` | `.1000000.` |  | `𝔇 → 𝔇 → 𝔹` | sign search (helper) |
| `⩾ᶻ` | `.1000001.` |  | `𝔇 → 𝔇 → 𝔹` | order on real Gaussian integers |
| `⫴` | `.1010011.` |  | `(α → β → γ) → (𝔖 α) → (𝔖 β) → (𝔖 γ)` | zip-with on streams |
| `⁂` | `.1010111.` |  | `α → (𝔖 α)` | constant stream |
| `Σ′` | `.1011111.` |  | `(ℚ[i] → ℚ[i]) → 𝔇 → 𝔇 → 𝔇 → ℚ[i] → (𝔖 ℚ[i])` | series driver (helper) |
| `↥` | `.1100101.` |  | `(𝔄 α) → (𝔗 α) → (𝔗 α) → (𝔗 α)` | lift a ↦ (a, 0) (the only way depths are reconciled) |
| `⟨⟩′` | `.1110101.` |  | `(𝔄 α) → (ℚ[i] → α) → (ℚ[i] → α) → ℚ[i] → α → (𝔖 α)` | inner-product partial sums (helper) |
| `⍳′` | `.1111100.` |  | `ℕ → ℕ → (𝔏 ℕ)` |  |
| `⋚ʳ` | `.10011011.` |  | `𝔇 → 𝔒` | sign of Re z, read off the digits (blocks of four) |
| `⋚ⁱ` | `.10011101.` |  | `𝔇 → 𝔒` | sign of Im z |
| `ℜᶻ` | `.10010001.` |  | `𝔇 → 𝔇` | Re z as a real Gaussian integer (linear time) |
| `ℑᶻ` | `.10010011.` |  | `𝔇 → 𝔇` | Im z as a real Gaussian integer |
| `⊟ᶻ` | `.10001011.` |  | `𝔇 → 𝔇 → 𝔇` | ℤ[i] subtraction (serial transducer, 47 carry numerals) |
| `⊖ᶻ` | `.10001100.` |  | `𝔇 → 𝔇` | ℤ[i] negation |
| `∅ᶻ` | `.10001111.` |  | `𝔇 → 𝔹` | is the Gaussian integer 0? |
| `⌕′` | `.10000010.` |  | `𝔇 → 𝔇` | adder carry table as a decision tree (generated) |
| `⌕⁺` | `.10000011.` |  | `𝔇 → 𝔇` | subtractor carry table t + 110 (generated) |
| `⌕⁻` | `.10000100.` |  | `𝔇 → 𝔇` | subtractor carry table t − 110 (generated) |
| `÷ᶻ` | `.10100111.` |  | `𝔇 → 𝔇 → 𝔇` | exact division in ℤ[i] (Hensel, from the low digits) |
| `gcdᶻ` | `.10101001.` |  | `𝔇 → 𝔇 → 𝔇` | binary gcd of real integers |
| `⫽ᶻ` | `.10101100.` |  | `𝔇 → 𝔇 → (𝔓 𝔇 𝔇)` | division with remainder of naturals (long division in base 4) |
| `⊡` | `.10100000.` |  | `𝔇 → 𝔇` | canonical digit string (trailing zeros removed, one pass) |
| `↓ᶻ` | `.10101110.` |  | `ℚ[i] → 𝔇` | the Gaussian integer of an integral value |
| `decⁿ` | `.101001110.` |  | `𝔇 → 𝕊 → 𝕊` | decimal digits of a natural (generated tables) |

**Further helpers** (named in doc 1, described in the source files): `+ˡ` `+ᵈ` `=ᶻ` `Any` `Axiom` `Axioms` `BDD` `Bag` `Bits` `Bᴷ` `Chclass` `Cls` `Code` `Dict` `Dist` `Dset` `Env` `FSet` `Fact` `FormalSystem` `GF` `Graph` `Guard` `HF` `Heap` `Hook` `Ideal` `LList` `Map` `Mat` `Modulus` `Naive` `Ord` `Package` `Param` `PermGroup` `Poly` `PolyMod` `ProofSystem` `Qbar` `Queue` `Rel` `Rule` `Set` `Sets` `Sig` `Structure` `Sub` `Sum` `System` `Term` `Theorem` `Theory` `Tree` `Verdict` `Zmod` `aaᴾ` `ab_st` `abel_gr` `abinv_gr` `abs_dc` `absᶻ` `acm` `acnorm′` `acosF_cx` `acoshF_cx` `acoshX_cx` `acoshq_cx` `ad_dm` `ad_fd` `ad_pl` `add_pl` `add_rg` `add_sv` `addaᵏ` `addb_sv` `addbᵏ` `addcᵏ` `adddᵏ` `addedge′` `addeᵏ` `addf_sv` `addfᵏ` `addgᵏ` `addhᵏ` `addiᵏ` `addjᵏ` `addkᵏ` `addlᵏ` `addmᵏ` `addnᵏ` `addoᵏ` `addrule` `adds_sv` `adler′` `adm_pl` `adr_pl` `adv_nt` `adz_pl` `adᴿ` `aeᴷ` `aff_sv` `agl_cx` `agmq_cx` `al_dc` `allreal_sv` `alt_st` `am` `an_gd` `andl_sv` `any_st` `anyᴷ` `ap_gr` `applya` `applyac` `applyc` `applyexact` `applyn′` `applyrule′` `applyrule″` `apps` `apr_sv` `ap′_gr` `ar_rg` `args²` `args¹` `arl_rg` `asinhC_cx` `asinhF_cx` `asinhR_cx` `asinhX_cx` `asinhq_cx` `asl_cx` `asm_sv` `assoc_gr` `asᵏ` `at2S_cx` `atF_sv` `atS_cx` `at_cx` `at_sy` `atan2R_cx` `atan2q_cx` `atanR_cx` `atanq_cx` `atom_sv` `atomindex` `atomᴾ` `atp_cx` `atpos_cx` `ats_sv` `atser_cx` `av_dm` `aw_md` `ax_md` `ax_sy` `axiom_sy` `b32_nt` `b64char′` `b64decgroup′` `b64group′` `b64last′` `b64val′` `b64wellformed′` `back′` `bat_nt` `batoms` `bby_nt` `bd_sy` `bdand` `bdiff` `bdimp` `bdnot` `bdor` `bdxor` `beq` `bern_cx` `berns_cx` `bevalc` `bevalt` `bfrompaths` `bfsexpand′` `bfsgo′` `bfsn_gr` `bfsn′_gr` `bgen′_gr` `biS_cx` `bi_md` `bi_sv` `bipcomp′` `bits_nt` `bitsᴷ` `bjS_cx` `bk_nt` `blake_dc` `blc_sv` `blen_cx` `blf_sv` `blk_sv` `blz_cx` `bmk` `bnᴰ` `bo_fd` `bool_dc` `boolatomsT` `boolpassT` `boolsyms` `boolᴷ` `bpaths` `bpv_gr` `bq_sv` `braceᴷ` `bre_sv` `brw_nt` `bsatisfiable` `bsc_nt` `bsetverdict` `bsgs_nt` `btq_cx` `btᴰ` `buch_rg` `burn_gr` `buᴰ` `bxor′` `bz_cx` `caesar′` `can_dc` `cands_gr` `canonT` `cat_sv` `cauchyᵖ` `cb_pl` `cbadd′` `cbcycle′` `cbdy′` `cbeuiter′` `cbeunext′` `cbfd′` `cbins′` `cblet′` `cblyn′` `cbmul′` `cbnth′` `cbplist′` `cbpnext′` `cbptri′` `cbrank′` `cbrm′` `cbstrip′` `cbunleh′` `cbwith′` `ccl_gr` `ccl′_gr` `cd_gd` `cd_pl` `cdᴷ₁` `cdᴷ₂` `cdᴷ₃` `cdᴷ₄` `cdᴷ₅` `cells_sv` `cent_gr` `centuryc′` `cf_fd` `cf_nt` `cfq_nt` `cfs_nt` `cfᶜ` `ch_gd` `chadd` `chain′` `charᴷ` `chcd` `chci` `chcl` `chcn` `chco` `chcp` `chcs` `chcu` `chcx` `chdigits` `chiS_cx` `chkey` `choose′` `chtable` `chunks′` `chz_pl` `chᴰ` `ciS_cx` `ci_dc` `cj_dm` `cj_fd` `cj_sv` `ckey` `cl_fd` `cl_gl` `cl_st` `clen_gr` `clen′_gr` `clo_sv` `clos_gr` `cm_fd` `cmb_pl` `cmd_pl` `cmp_nt` `cmp_pl` `cmp_sv` `cmpl_sv` `cmpo_gr` `cmpp_gr` `cmps_gr` `cmpu_gr` `cmpᵏ′` `cn_gd` `cn_pl` `cn_sv` `cnd_fd` `cnt_sv` `codeᴷ` `cof_sv` `colr_gr` `combinations′` `comm_gr` `comp_gr` `compile` `compiledof` `compiledtable` `compsgo′` `conjR_cx` `conj_gr` `conjevents` `constᴾ` `cop_rg` `core_dc` `corehook` `cosR_cx` `cosS_cx` `coshS_cx` `coshᴾ` `cos′_gr` `coᴰ` `coᵏ` `cp_dm` `cp_la` `cp_pl` `cpfour′` `cplx_sv` `cpq_sy` `cpr_pl` `cpthree′` `cptwo′` `cpxR_cx` `crcbyte′` `crcstep′` `crf_pl` `crosses′` `crow_gr` `crs_nt` `cs_gd` `cst_sv` `csⱽ` `ct_gd` `ct_lv` `ctg_pl` `ctl_pl` `ctx_nt` `ctz_pl` `ctᴷ` `cv_gd` `cvp_nt` `cwᴰ` `cyc_gr` `cyc_nt` `cycap_gr` `cycl_gr` `cycleyear′` `cycs_gr` `cycz_gr` `cyc′_gr` `cysub_gr` `cz_sv` `czr_sv` `czz_sv` `d^` `daS_cx` `dayof′` `dd_fd` `dd_la` `ddf_pl` `ddh_pl` `ddp_nt` `ddp_pl` `dd′_gr` `decᵈ` `dec⁸` `defaultnames` `degs_gr` `dense_dc` `dep_sv` `der_pl` `det′` `deᴷ` `dfb_sv` `dfsgo′` `dg_pl` `dgq_cx` `dgs_pl` `diag2_cx` `difR_cx` `diff_gr` `dif′` `dih_gr` `dijgo′` `disc` `distgo′` `distᴷ` `divR_cx` `divu_gr` `dk_pl` `dkget` `dkgetd` `dks_pl` `dl_fd` `dlt` `dlz_nt` `dlz_pl` `dlz′_nt` `dmm_pl` `dn_cx` `dnr_cx` `dok_dm` `domU_sv` `domaincons` `dot′` `dpp_nt` `dprod_gr` `dq_gd` `dq_pl` `dr_fd` `dr_nt` `dr_pl` `dred_nt` `dropj4_cx` `dropj_cx` `dropl_cx` `dropl_pl` `dropn4_cx` `dropn_cx` `dropu_gr` `dropz′` `drop′` `drw_nt` `drz_pl` `dsc_dm` `dsg_dm` `dsm_nt` `dstu_gr` `dsᴰ` `dsᴱ` `dtᴹ` `dv_fd` `dv_nt` `dv_pl` `dvd_rg` `dvdu_gr` `dvg_nt` `dvm_pl` `dvn_pl` `dvo_nt` `dvq_pl` `dvr_pl` `dvs_pl` `dvs′_pl` `dvᴾ` `dz⁰` `d²ˡ` `d×` `d⁺` `ea_gd` `easterh′` `easterl′` `easterm′` `easterx′` `ech_sv` `ed_fd` `edf_pl` `edg_gr` `edges′` `eds_pl` `edv_pl` `edz_pl` `eeq_cx` `efuel` `eg_fd` `eg_nt` `egg_nt` `egi_nt` `egm_pl` `egz_nt` `egz_pl` `egᵏ` `egᵏ′` `ehooks` `eiS_cx` `einR_cx` `einS_cx` `eiᴰ` `ekind` `ekl_cx` `ekq_cx` `el2u_cx` `el_st` `elemT` `elem′` `elim′` `elm_sv` `elt` `elts_st` `elᴰ` `emb_st` `emq_cx` `enames` `encᴾ` `encᵃ` `encᵐ` `ensure′` `enum_st` `enᴷ` `eord_gr` `epos_sv` `eprec` `eprops` `eq_st` `eqe_rg` `eql_gr` `eqo_gr` `eqs_gr` `eqterm_rg` `equ_gr` `equp_gr` `eqz_nt` `eqᴬ` `eqᴰ` `eqᵏ` `erfS_cx` `erules` `es_pl` `esig` `esym` `etok` `eul_cx` `eur_cx` `evQ′` `ev_gd` `ev_pl` `evl_gr` `evs_sv` `evz_sv` `ev²` `ev¹` `evᵏ` `evᵖ` `ex_dc` `ex_sy` `excess_cx` `expR_cx` `expS_cx` `exp_sv` `expd_sv` `expq_cx` `expqz_cx` `expᴾ` `exᴰ` `exᴾ` `e₂ᴰ` `fA_sv` `fAnd_sv` `fC_sv` `fO_sv` `fOr_sv` `fa_fd` `fa_sv` `factᴷ` `fact′` `faᴷ` `fb_sv` `fbp_nt` `fbᵏ` `fc_fd` `fc_sv` `fcl_sv` `fcq_nt` `fcr_nt` `fct_nt` `fcᴷ` `fcᴹ` `fdb_nt` `feᵏ` `ff_fd` `fi_la` `fi_nt` `fi_sv` `fin_st` `fin_sv` `findindex′` `find′` `first_sv` `firstjust` `fixΦ_sv` `fix′_gr` `fiᴿ` `fk_gd` `fl_cx` `fl_sv` `fle_dm` `flip_sv` `flo_sv` `fls_nt` `flᵏ` `fmabs` `fmadd` `fmg_dm` `fmisbad` `fmloopb` `fmloopb′` `fmnormb` `fmpathok` `fmscale` `fmscaleb` `fmtight` `fmtight′` `fmvarsonly` `fnde_gr` `fnz_gr` `fok_dm` `foᵏ` `fo′` `fpadd′` `fpderiv′` `fpdivmod′` `fpegcd′` `fpeval′` `fpfactor′` `fpgcd′` `fpirreducible′` `fplᴷ_dm` `fpmonic′` `fpmul′` `fpneg′` `fpoly′` `fppowmod′` `fpquo′` `fprem′` `fproots′` `fpscale′` `fpsub′` `fr_pl` `frc_nt` `freeᴷ` `from_dc` `frombdd` `frombits′` `fromfactor` `frommono` `frompoly` `fromroman′` `fromterm` `fs_pl` `fsa_dc` `fsf_pl` `fsm_pl` `fst_rg` `fsᵏ` `fuel` `fwd′` `fx_dc` `fxc_pl` `fxm_pl` `fxq_pl` `fy_nt` `gamS_cx` `gaussianᴿ` `gaussᴷ` `gb_rg` `gc_fd` `gcd_pl` `gcdᶻ′` `gcmp_nt` `gcp_pl` `gcᵏ` `gd_dm` `gdv_pl` `gen_gr` `gent_nt` `gen′_gr` `geu_gr` `gf_sv` `gfa_nt` `gfadd′` `gfchar′` `gfconjugates′` `gfdeg_fd` `gfdegree′` `gfdiv′` `gfelements′` `gfelement′` `gffrob′` `gfinv′` `gfisprimitive′` `gfissquare′` `gflog′` `gfminpoly′` `gfmodulus′` `gfmul′` `gfneg′` `gfnorm′` `gforder′` `gfpow′` `gfprimitive′` `gfroots′` `gfsize′` `gfsqrt′` `gfsub′` `gftrace′` `gfᴷ` `gfᴿ` `gf′` `ggcdᶻ` `ggen_gr` `ggen′_gr` `gi_pl` `gl_sv` `glet′` `gminv_nt` `gmlet′` `gmq_cx` `gmᴾ` `gok_dm` `gp3_nt` `gpe_nt` `gpi_nt` `gpm_nt` `gpq_pl` `gpr_pl` `gps_nt` `gpw_pl` `gpᴷ_dm` `gr_sy` `graphᴷ` `grationalᴿ` `gratᴷ` `grp_gr` `grp_sv` `grp′_gr` `grᴹ` `gsys_sy` `gx_sy` `gz_dc` `gz_pl` `gzi_pl` `hasO_sv` `has_dc` `hasop_sv` `hasprop` `hb_cx` `hb_dm` `hcᴷ` `heads′` `hexdigit′` `hexval′` `hfx_pl` `hfᴷ` `hfᴷ′` `hk_sy` `hl_pl` `hla_pl` `hlf_nt` `hlp_cx` `hm_gr` `hmerge` `hmk` `hp_fd` `hpr_nt` `hrank` `hs_pl` `hsum_cx` `hsum_nt` `hullpush′` `hv_pl` `hwᴰ` `iand` `iapply` `iapplyimp` `idchar` `idealᴷ` `idecide` `idstart` `idx_la` `idx_sv` `idx′_gr` `idz_sv` `ieccoef` `ieg_pl` `iff_gd` `iff_md` `ig_pl` `igp_nt` `iimp` `iinvl` `ileft` `ilᵏ` `imR_cx` `imᵏ` `imᵏ′` `in_fd` `inclass′` `indeg′` `ing2_gr` `ing_gr` `inl_gr` `inon` `inorm` `inp_gr` `inrange′` `ins_gr` `ins_rg` `ins_sv` `insk_sv` `insl_rg` `insp_sv` `insr_sv` `insᴾ` `insᵐ` `ins′` `intPairᴷ` `intatoms` `integerᴿ` `intpass` `intᴷ` `invR_cx` `inv_gr` `inv_pl` `invs_gr` `inᴷ` `ior` `iotau_gr` `iotau′_gr` `ip_pl` `ipr_pl` `iprove` `iprove′` `ipw_nt` `iq_sy` `irc_sv` `irr_dm` `irreduciblepoly′` `irt_nt` `irt′_nt` `irun_sv` `isC_sv` `isNᵏ` `isQᵏ` `isU_sv` `isZᵏ` `isaff_sv` `isc_sv` `iscont′` `isd_gd` `isd_pl` `isf_dc` `isg_gl` `isg_nt` `isimp` `isint_cx` `islat` `isletter′` `islower′` `isneg_cx` `isneg_sv` `iso_gr` `iso_pl` `isofield′` `isol_pl` `isopchar` `ispr_nt` `isprimitivepoly′` `ispunc` `isreal_cx` `issq_nt` `ist_dc` `it_pl` `ivl_cx` `ivᴹ` `ivᴿ` `jac_nt` `jn_cx` `jn_nt` `jnᵏ′` `kdec_nt` `kenc_nt` `keyshift′` `kfactor_dm` `ki_gd` `kindnum` `kle_sv` `kmerge_gr` `kmul_nt` `kn_md` `knrm_nt` `ko_sv` `kone_nt` `kpw_nt` `kpw′_nt` `kr_gd` `kruskalgo′` `ksort_gr` `ksp_dm` `kv_gd` `kw_gd` `ky_gd` `kᵏ` `lAdd_sv` `lCnj_sv` `lDiv_sv` `lEmb_sv` `lEq_sv` `lGe_sv` `lGt_sv` `lIm_sv` `lLe_sv` `lLt_sv` `lMul_sv` `lNe_sv` `lNeg_sv` `lNoUnf_sv` `lPow_sv` `lRe_sv` `lSplit_sv` `lSqrt_sv` `lSub_sv` `la_gd` `label_in` `lastrun_sv` `laᴰ` `lb_cx` `lbk_cx` `lbq_cx` `lcl_nt` `lcmu_gr` `lcmu′_gr` `lcn_gd` `lcn_nt` `lco_sv` `lcode_sv` `lcᴰ` `ldv_sv` `le_cx` `leaf_st` `lens_gr` `lenu_gr` `leq_cx` `levfold′` `lev′` `lex_rg` `lex_sv` `lfa_sv` `lfb_sv` `lg2_cx` `lg2d_cx` `lg2u_cx` `lg_fd` `lgl_cx` `lgq_cx` `lgs_cx` `lgw_cx` `lgz_cx` `lhs_sv` `liS_cx` `li_dm` `li_gd` `lin_pl` `lk_pv` `lku_sv` `ll_sv` `llistᴷ` `lmul_cx` `ln2_cx` `ln2a_cx` `lnᴰ′` `logR_cx` `logS_cx` `logcR_cx` `logpos_cx` `logq_cx` `look` `lpS_cx` `lpe_nt` `lsp_nt` `lst_nt` `lt_cx` `lt_nt` `ltc_pl` `lub_la` `lud_la` `luf_la` `lug_la` `luhnsum′` `luhnval′` `lun_la` `lup_la` `lu′` `lv_lv` `lv_pl` `lwS_cx` `lwdom_cx` `lwl_cx` `lwn_cx` `lwq_cx` `l₂ᴰ` `l₅ᴰ` `m35_nt` `m3_nt` `mag_cx` `magp_cx` `mapᴷ` `matᴷ` `maxu_gr` `mb_pl` `mbᵏ` `mcmp_rg` `mctx_nt` `md_fd` `mdeg` `mdp_pl` `mdv_rg` `medsorted′` `mem_gr` `mem_sv` `meq` `meq_la` `mexp_la` `mfac_pl` `mflat_la` `mgᴰ` `mid′` `minim_rg` `minv_nt` `mir_sv` `mk_cx` `mk_dm` `mkhooks` `mkq_cx` `mktheory` `ml_dm` `ml_fd` `mlex` `mlm_pl` `mlr_pl` `mlt_nt` `mlz_pl` `mm_pl` `mmᴾ` `mn_nt` `mnc_fd` `mnm_pl` `mo_fd` `mod_nt` `mon_pl` `mon_rg` `mono_rg` `mono_sv` `monthof′` `moᴰ` `mp_fd` `mp_la` `mpadd_sv` `mpc_sv` `mpconst_sv` `mpl_pl` `mpmap_sv` `mpmul_sv` `mpneg_sv` `mpow_la` `mppow_sv` `mpscale_sv` `mpv_sv` `mpw_nt` `mpᴷ` `mpᴷ_dm` `mpᴹ` `mr_nt` `mrb_nt` `mrg_nt` `mrg_rg` `mrg_sv` `mrgc_nt` `mrgl_nt` `mrl_nt` `msim_sv` `msort_nt` `mt_sy` `mtm_rg` `mu_fd` `mu_sv` `mulR_cx` `mul_pl` `mul_rg` `mult_la` `mulu_gr` `muᴿ` `mv_sv` `mw_la` `mxᴰ` `mz_cx` `m₂ᴹ` `n2_rg` `n_gr` `natPairᴷ` `natmode` `nats_cx` `natᴷ` `nc_pl` `ndv_pl` `negR_cx` `neg_cx` `neg_pl` `negaᵏ` `negbᵏ` `negcᵏ` `negdᵏ` `negeᵏ` `negΦ_sv` `nf_dc` `nf_fd` `nf_rg` `nfc_pl` `nfcharpoly′` `nfd_dm` `nfdegree′` `nfdiscriminant′` `nfe_dm` `nfisintegral′` `nfmatrix′` `nfminpoly′` `nfnorm′` `nfr_dm` `nfs_sy` `nftrace′` `ng_fd` `ng_pl` `ngp_nt` `ngᴿ` `nh_gd` `niᴿ` `nl_rg` `nm_dm` `nm_gd` `nm_gl` `nm_md` `nmᴰ` `nmᴰ′` `nm₂ᴷ` `nm₃ᴷ` `nn_dc` `nn_rg` `no_md` `nocst_sv` `normR_cx` `normR′` `norm_gr` `norm_sv` `not_st` `noᵏ` `np_gr` `npi_cx` `nr_sv` `nrm_nt` `nrm_rg` `nsr_pl` `nt_sv` `nthu_gr` `nub_st` `num_st` `numirreducible′` `nums_gr` `numtok` `nvⱽ` `nw_cx` `nwt_cx` `nwᴰ` `nx_gd` `nxo_nt` `nxp_nt` `nz_nt` `nz_pl` `nzr_gr` `nzr_la` `n′_gr` `obn_dm` `obᵏ` `occ_st` `odd_gr` `odd_nt` `odl_nt` `odᴷ_dm` `og_dm` `okb_sv` `ol_pl` `olp_pl` `one_rg` `op_st` `opr_pl` `or_gd` `or_gl` `orb_gr` `orbs_gr` `orbs′_gr` `orb′_gr` `ord_nt` `ordu_gr` `ordᴷ` `orl_sv` `orp_dm` `orq_nt` `orth_pl` `orᴮ` `os_dm` `ot_pl` `outA_sv` `outI_sv` `outR_sv` `out_sv` `outg_gr` `outp_gr` `p2_pl` `p4_nt` `pa_gd` `pa_sv` `pad_gr` `pad_rg` `padd` `pad′_gr` `pair_sy` `pairn_dc` `pairn_sy` `pairs_rg` `par_sv` `pargo′` `pargs` `pargsend` `pargs′` `parity′` `parl_sv` `pat_nt` `pathalts` `pathconsistent` `patom` `patorder` `paᵏ` `pb_sv` `pbinder` `pbits′` `pcall` `pcallorvar` `pcbyte′` `pcgo′` `pch_cx` `pch_dm` `pchain_pl` `pcst` `pctx_nt` `pdg_dm` `pdq_pl` `pe_gd` `perm_gl` `permgroupᴷ` `permi_gr` `permm_la` `perms_gr` `pexpr` `pf_sv` `pfa_sv` `pfalses′` `pfb_sv` `pfmmul` `pfo_dm` `pfpow` `pfᵏ` `pf′_pl` `pg_lv` `pge_dm` `pgh_dm` `pgo′` `pgᴷ_dm` `pgᴹ` `pi_cx` `pi_fd` `pia_cx` `pickgo′` `picks′` `pick′` `pident` `pih_cx` `pin_gl` `plS_cx` `pld_cx` `plneg_cx` `ploop` `plq_cx` `plᵏ` `pm_sv` `pmd_nt` `pmul` `pmᴿ` `pmᵏ` `pn_fd` `pneg` `pol_sv` `polybits′` `polyhook` `polymodᴷ` `polymodᴿ` `polysqfree_pl` `polyᴷ` `polyᴿ` `pop` `pos_cx` `posr_gr` `pos′_gr` `pow_rg` `powu_gr` `powᴾ` `powᶻ′` `pp_pl` `ppd_dm` `ppl_nt` `ppos_pl` `pprefix` `pprefixop` `pps_nt` `ppunct` `ppw_cx` `ppw_gr` `pqᴷ_dm` `pr_fd` `prep` `primeu_gr` `primitivepoly′` `prl_nt` `prm_nt` `probatoms` `probevents` `probhook` `probrows` `prop_dc` `propᴷ` `prs_nt` `prt_nt` `prz_pl` `prᴰ` `prᴰ′` `prᵏ` `ps_pl` `ps_rg` `pscale` `psdapplicable′` `psdatoms′` `psdcell′` `psdclass′` `psddeg′` `psdmat′` `psdneg′` `psdokmono′` `psdpos′` `psdrowzero′` `psdsign′` `psdsum′` `psd′` `pshl′` `pshr′` `psr_pl` `pst_pl` `psum` `psw_cx` `pteq′` `ptle′` `pts_sv` `punbits′` `pvo_nt` `pvp_nt` `pvt_la` `pw2_cx` `pw_fd` `pw_gr` `pw_nt` `pw_pl` `pw_rg` `pwl_pl` `pwm_pl` `pwq_pl` `pwr_sv` `pwz_nt` `pxorl′` `pxs′` `pzᴷ` `p₂ᴰ` `p₃ᴰ` `q4_gl` `qa_pl` `qadd_cx` `qbarᴷ` `qd_sv` `qdiv_cx` `qdᴷ` `qeᴷ` `qinterp′` `qk_sv` `qmul_cx` `qnorm` `qnr_nt` `qo_fd` `qok_dm` `qr_sv` `qrc_sv` `qrl_nt` `qs_pl` `qsub_cx` `qtᴷ` `quadc′` `quadsign` `quo_pl` `quoteᴷ` `quoᵏ` `quoᶻ` `quᴷ₁` `quᴷ₂` `quᴷ₃` `quᴷ₆` `qz_pl` `qzi_pl` `ra_dm` `ra_gd` `ratQ′` `rat_dc` `rationalᴿ` `ratᴷ` `ra₂_gd` `rb_lv` `rb_pl` `rb_sv` `rc_pl` `rcd_pl` `rcf_sv` `rcn_sv` `rcᴰ` `rd_pl` `rdc_nt` `rdⱽ` `reR_cx` `re_md` `realc` `realᶻ` `red_dc` `red_la` `red_rg` `redr_gr` `refls_gr` `reg_gr` `regs_sv` `reg′_gr` `rel_cx` `rel_sv` `relax′` `relcanon` `relhook` `relhook′` `relsym_sv` `relt_sv` `rem_pl` `remᵏ` `remᶻ` `replace′` `reqs′_gr` `res_pl` `reᵏ` `reᵏ′` `rf_pl` `rfc_pl` `rg_pl` `rgc_pl` `rgp_pl` `rgq_cx` `rgt_pl` `rhc_nt` `rhi_sv` `rhl_sv` `rho_nt` `rhu_sv` `rkl_sv` `rl_pl` `rl_sv` `rle_gr` `rle′_gr` `rlo_sv` `rm` `rm_fd` `rm_pl` `rmac` `rmc` `rml` `rmm_pl` `rmv_pl` `rnd_nt` `rnd²` `rndᶻ` `ro_fd` `roman′` `rootS_cx` `rootu_cx` `rots_gr` `row_dc` `rq_pl` `rq_sv` `rqf_sv` `rqg_sv` `rr_gl` `rr_pl` `rrefp_la` `rref′` `rr²` `rr¹` `rs_pl` `rsc_pl` `rsf_pl` `rsix_cx` `rst_nt` `rsz_pl` `rt_fd` `rt_pl` `rts_sv` `ru_sv` `ru_sy` `rul2_cx` `rulc_sy` `rule_eq_sy` `rule_sy` `ruler_cx` `runc_sv` `runs_sv` `rv_dm` `rv_gd` `rvᴹ` `rvᵏ` `rwᴰ` `rwᴷ_dm` `rxalt′` `rxatom′` `rxcat′` `rxclassp′` `rxdigits′` `rxescape′` `rxescchar′` `rxfindgo′` `rxitems′` `rxlbrack′` `rxlongest′` `rxlparen′` `rxl′` `rxrbrack′` `rxreplacego′` `rxrep′` `rxrparen′` `rxsearchgo′` `rxspace′` `rxsplitgo′` `rxsub′` `rxsuffix′` `rxword′` `r×` `r÷` `r⁺` `r⁻` `r₂ᴰ` `r∗` `s2c_nt` `s2p_nt` `s2s_nt` `sEs_cx` `sa_md` `sa_pl` `sadd` `same_st` `sb_fd` `sbig` `sbm_pl` `sbq_fd` `sbz_pl` `sbᴾ` `sc4_cx` `sc_fd` `sca_rg` `scales′` `scard` `sched` `sclR_cx` `scl_cx` `scl_pl` `scm_pl` `scz_pl` `scᴰ` `sdiff` `sdᴷ` `sdᴷ′` `sdⱽ` `se_dm` `seq_md` `serE_cx` `serEl_cx` `serN_cx` `serNl_cx` `ser_cx` `serl_cx` `set_under` `setrel` `setrelneg` `setscheck` `setsok` `setsᴷ` `setᴷ` `set′` `seᴷ` `sf_fd` `sf_gd` `sfd_nt` `sfi_dm` `sfl_nt` `sfr_nt` `sft_dm` `sfᴮ` `sg_dm` `sg_gd` `sg_md` `sg_nt` `sg_pl` `sg_sv` `sgn_pl` `sgn_sv` `sgp_gr` `sgrs_gr` `sgr′_gr` `sh_la` `shiS_cx` `shiftletter′` `shn_cx` `shoelace′` `showbase′` `showⁱ` `shⱽ` `siS_cx` `sift_st` `sigadd` `sim_sv` `simplify_under` `simplifyl` `simp′` `sinR_cx` `sinS_cx` `single_sv` `sinhS_cx` `sinhᴾ` `sinter` `sinv_gr` `siᴷ` `sjoin` `sl_pl` `slet′` `slm_pl` `slq_nt` `slr_nt` `smallnames′` `smeet` `smem` `sminterm` `smul` `sneg` `snf_gr` `snp_gr` `snᵏ` `solv_gr` `solved_gd` `solve′` `sord` `sorted_rg` `sosD_sv` `sosF_sv` `sosG_sv` `spS_cx` `sp_fd` `spf_cx` `spine` `spine′` `spl_gl` `spl_nt` `split_gr` `splitat′` `splitneg` `splitpos` `spl′` `spoly_rg` `spow` `spower` `spr_nt` `spr_pl` `sprob` `sprod` `spsp_nt` `spt_gl` `sq2_cx` `sq_dm` `sq_fd` `sqchain_pl` `sqfp_sv` `sqj_cx` `sqm_nt` `sqn_nt` `sqp_pl` `sqq_gl` `sqr_nt` `sqrtR_cx` `sqrtS_cx` `sqrtpos_cx` `sqrtq_cx` `sqs_nt` `sqz_nt` `sq⁺` `sr2_sv` `sr3_sv` `sr_dc` `sr_dm` `sr_sv` `srdiv` `srs_pl` `srt_gl` `srt_sv` `srⱽ` `sset` `ssl_nt` `ssr_nt` `ssub` `ssubset` `ssubsetz` `st_pl` `st_sy` `step` `stp_nt` `strᴷ` `stᴷ` `sub_pl` `sub_rg` `sub_sv` `subaᵏ` `subbᵏ` `subcᵏ` `subdᵏ` `subeᵏ` `subfᵏ` `subgᵏ` `subhᵏ` `subiᵏ` `subjᵏ` `subkᵏ` `sublᵏ` `submᵏ` `subnᵏ` `suboᵏ` `subs_gr` `subs_la` `subsequences′` `subsetl` `subu_gr` `subΦ_sv` `subᴷ` `sumR_cx` `sum_gl` `sunion` `suˢ` `suᴷ` `sv_nt` `sv_sv` `sw_md` `swap_gr` `swp_gr` `sy_pl` `syeq` `syl_gr` `syle` `sylt` `syl′_gr` `symᶜ` `sz_pl` `s¬` `sⁱᶠ` `s₂ˢ` `s₃ˢ` `s⇒` `s⇔` `s∧` `s∨` `s⊤` `s⊥` `s⊻` `ta_sv` `tab_gl` `tails′` `takeu_gr` `take′` `tan_nt` `tand` `tang_cx` `tapp₁` `tapp₂` `tb_sv` `tbᵏ` `tcj_sv` `td_md` `td_nt` `tdp_nt` `tds_nt` `tdv_sv` `tensnames′` `teql` `tf_sy` `tfalse` `tg_gd` `tg_nt` `tg_sy` `th_gd` `thabelian` `thabelianaxioms` `thabeliandoc` `thabeliansig` `thabeliantheorems` `tharith` `tharithaxioms` `tharithdoc` `tharithrules` `tharithsig` `thariththeorems` `thaxioms` `thclassical` `thclassicalaxioms` `thclassicaldoc` `thclassicaltheorems` `thclosure` `thclosure′` `thcmonoid` `thcmonoidaxioms` `thcmonoiddoc` `thcmonoidrules` `thcmonoidsig` `thcmonoidtheorems` `thconflicts` `thcore` `thcoreaxioms` `thcoredoc` `thcorerules` `thcoresig` `thcoretheorems` `thdefault` `thdoc` `thelliptic` `thellipticaxioms` `thellipticdoc` `thellipticrules` `thellipticsig` `thelliptictheorems` `theoremᴷ` `thetcs` `thetcsaxioms` `thetcsdoc` `thetcsrules` `thetcssig` `thetcstheorems` `theuclid` `theuclidaxioms` `theucliddoc` `theuclidrules` `theuclidsig` `theuclidtheorems` `thgroup` `thgroupaxioms` `thgroupdoc` `thgrouprules` `thgroupsig` `thgrouptheorems` `thhilbert` `thhilbertaxioms` `thhilbertdoc` `thhilbertrules` `thhilbertsig` `thhilberttheorems` `thhooks` `thhyperbolic` `thhyperbolicaxioms` `thhyperbolicdoc` `thhyperbolicrules` `thhyperbolicsig` `thhyperbolictheorems` `thincidence` `thincidenceaxioms` `thincidencedoc` `thincidencerules` `thincidencesig` `thincidencetheorems` `thintegers` `thintegersaxioms` `thintegersdoc` `thintegersrules` `thintegerstheorems` `thintuitionistic` `thintuitionisticaxioms` `thintuitionisticdoc` `thintuitionistictheorems` `thlattice` `thlatticeaxioms` `thlatticedoc` `thlatticerules` `thlatticesig` `thlatticetheorems` `thlookup` `thmonoid` `thmonoidaxioms` `thmonoiddoc` `thmonoidrules` `thmonoidsig` `thmonoidtheorems` `thname` `thpeano` `thpeanoaxioms` `thpeanodoc` `thpeanorules` `thpeanosig` `thpeanotheorems` `thpiecewise` `thpiecewiseaxioms` `thpiecewisedoc` `thpiecewiserules` `thpiecewisesig` `thpiecewisetheorems` `thprob` `thprobaxioms` `thprobdoc` `thprobrules` `thprobsig` `thprobtheorems` `thprune` `threals` `threalsaxioms` `threalsdoc` `threalstheorems` `threquires` `thrules` `thsets` `thsetsaxioms` `thsetsdoc` `thsetsrules` `thsetssig` `thsetstheorems` `thsig` `ththeorems` `thtopology` `thtopologyaxioms` `thtopologydoc` `thtopologyrules` `thtopologysig` `thtopologytheorems` `thzfc` `thzfcaxioms` `thzfcdoc` `thzfcrules` `thzfcsig` `thzfctheorems` `tisapp` `tisnum` `tisvar` `tk_gd` `tk_nt` `tkᵏ` `tl_dm` `tl_md` `tle` `tltl` `tm_lv` `tm_md` `tm_pl` `tm_rg` `tm_sv` `tmapargs` `tmatchl` `tmp_sv` `tmpa_sv` `tmpb_sv` `tnot` `tnub` `tnumval` `tobdd` `tobdd′` `tobits′` `top_st` `topogo′` `topoly` `topolyapp` `tor` `tpo_sv` `tprintapp` `tprintapp′` `tprintarg` `tprintcall` `tpw_sv` `tpᵏ` `tr2_fd` `tr3_fd` `tr_cx` `tr_fd` `tr_sv` `transpose′` `trc₀` `trc₁` `trdel` `trdiff` `tre_gr` `treeᴷ` `treq` `trfilter` `trfoldr` `trg_dm` `trget` `trim_pl` `trimᵖ` `trint` `trinter` `tritems` `trj_cx` `trkey` `trmap` `trmk` `trows_cx` `trp_cx` `trput` `trsize` `trunion` `trv` `trz_pl` `trᴹ` `ts_nt` `tsc_cx` `tsc_nt` `tsp_cx` `tsq_pl` `tsq_sv` `tsr_nt` `ttrue` `tup_dc` `tups_gr` `tval_gr` `tvars′` `two_st` `txᴰ` `tz_nt` `u_gr` `ub_cx` `ube_cx` `ubs_cx` `uc_gd` `uc_gr` `uc′_gr` `ud_gd` `ud_nt` `ue_gd` `uf_gd` `ukh_cx` `ul_nt` `um_nt` `umerge_gr` `un_lv` `un_md` `un_sv` `unary_cx` `unk_sv` `unreserved′` `unwind′` `unᴿ` `up_cx` `up_nt` `up_pl` `upl_nt` `up²` `use_sv` `usort_gr` `utf8char′` `utf8go′` `utf8next′` `utⁿ` `uvec_gr` `u′_gr` `v2_nt` `v2′_nt` `va_gd` `val_st` `valid` `varof_sv` `vat_pl` `vaᴮ` `vb_gd` `verdictᴷ` `vigenerego′` `vmi_pl` `vn` `vn_rg` `vpi_pl` `vr_pl` `vs_gd` `vuse_sv` `vv_md` `waddedge′` `wdᴰ` `wensure′` `wf_sy` `whit` `wil_nt` `wix_gr` `wix′_gr` `wnᴷ` `wordsgo′` `wordshundred′` `wordsthousand′` `wq_dm` `ws_gd` `xeg_pl` `xm_pl` `xs_pl` `yearc′` `yl_pl` `yun_pl` `z_pl` `zc_dc` `zelems` `zemS_cx` `zem_cx` `zer_sv` `zetaS_cx` `zf_pl` `zfchook` `zfe_cx` `zis_cx` `zl_cx` `zl_fd` `zm_pl` `zm_sv` `zmk` `zmodᴷ` `zmodᴿ` `zneg_cx` `zpl_cx` `zq_pl` `zrᴿ` `zs_pl` `zset` `zset_sv` `zw_gr` `zwᴷ` `zwᵏ` `¬³` `¬ₑ_md` `·ᴾ` `·ᵖ` `½ᶻ` `×⁴ᵈ` `÷ᴴ` `Σᴾ` `Ω` `βs` `βᶜ` `λᶜ` `ᶜ^` `ᶜ^ᴿ` `ᶜatan` `ᶜcos` `ᶜcosh` `ᶜdatum` `ᶜelt` `ᶜenum` `ᶜenumᴿ` `ᶜexp` `ᶜknown` `ᶜlog` `ᶜnamed` `ᶜnative` `ᶜroot` `ᶜsetb` `ᶜsin` `ᶜsinh` `ᶜundefᴷ` `ᶜ¬` `ᶜ÷` `ᶜ÷ᴿ` `ᶜΣ` `ᶜℑ` `ᶜℑᴿ` `ᶜℜ` `ᶜℜᴿ` `ᶜ⇒` `ᶜ⇔` `ᶜ⇡` `ᶜ∁ᶜ` `ᶜ∃Ω` `ᶜ∈ᶜ` `ᶜ∖ᶜ` `ᶜ∗` `ᶜ∗ᴿ` `ᶜ√` `ᶜ∧` `ᶜ∨` `ᶜ∨Ω` `ᶜ∩ᶜ` `ᶜ∪ᶜ` `ᶜ∷` `ᶜ≐` `ᶜ≐ᴿ` `ᶜ≠` `ᶜ≠ᴿ` `ᶜ≠ᶜ` `ᶜ≺` `ᶜ≺ᴿ` `ᶜ≻` `ᶜ≻ᴿ` `ᶜ⊆ᶜ` `ᶜ⊕` `ᶜ⊖` `ᶜ⊖ᴿ` `ᶜ⊗` `ᶜ⊘` `ᶜ⊛` `ᶜ⊞` `ᶜ⊟` `ᶜ⊟ᴿ` `ᶜ⊠` `ᶜ⊤` `ᶜ⊥` `ᶜ⋔` `ᶜ⩽` `ᶜ⩽ᴿ` `ᶜ⩾` `ᶜ⩾ᴿ` `ᶜ𝔲` `‖` `⁴ᴸ` `⁴ᶻ` `ℑᵏ` `ℑᶻ′` `ℕ²` `ℚ[i][x]` `ℚ[i][𝐱]` `ℜᶻ′` `ℤ²` `⇑ᶜ` `⇓ᶜ` `∂′` `∃Ω` `∅ᴷ` `∅ᵖ` `∗ᴾ` `∗ᵃ` `∗ᵖ` `√?ᶜ` `√merge` `√ᑫ` `√ᶜ′` `√ᶻ` `√ᶻ′` `√ᶻⁱ` `√⁺?ᵃ` `√⁺′` `∧³` `∧ᵈ` `∨³` `∨ᵈ` `≖ⁿ` `≡ᵃ` `≡ᵐ` `≡ᶜ` `⊖ᴾ` `⊖ᵏ` `⊖ᵖ` `⊞ᴾ` `⊞ᵖ` `⊞ᶜ′` `⊟ᵏ` `⊟ᶜ` `⊟ᶜ′` `⊠ᴾ` `⊠ᵏ′` `⊠ᵐ` `⊠ᵖ` `⊡′` `⊻ᵈ` `⋚ʳ′` `⋚ⁱ′` `⌄⁴` `⌊½⌋ᶻ` `⌊ᶻ` `⌜ᶻ` `①` `②` `③` `④` `⑤` `⑥` `⑦` `⑧` `⑨` `⓪` `⟐′` `⩾⁰` `⫽ᶻ′` `𝐅` `𝐓` `𝒦` `𝒮` `𝔎` `𝔡` `𝔲` `𝕊²` `𝕓⁴` `𝕻` `𝕽` `𝟏`
