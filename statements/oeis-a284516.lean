import Mathlib

/-!
# A284516: every intrinsically possible positive integer eventually appears

Source: https://oeis.org/A284516
Credit: @markbentzjr

A284516 is the lexicographically earliest sequence of distinct positive integers such that, in the
concatenation of all decimal digits, the nearest other occurrence of every digit `d` has exactly
`d` digits between the two occurrences. Equivalently, the nearest other occurrence is at positional
distance `d + 1`. The OEIS page says: "It can be conjectured that any number which is not an
intrinsically impossible term will eventually appear."

Conventions:
- Sequence indices are zero-based in Lean: `a 0` is the first displayed term `1`.
- Decimal digits are written most-significant digit first. `Nat.digits 10 n` is little-endian, so it
  is reversed; the zero digit string of `0` is `[0]` (although `0` is not an allowed term).
- The OEIS program treats `0` as already forbidden, so the sequence consists of positive integers.
  The concatenation has no separators. A digit at position `i` in term `f n` has global position
  `(lengths of the preceding terms).sum + i`.
- As in the approved A329572 statement, lexicographically earliest is encoded literally: a finite
  prefix is extendable when some valid sequence starts with it, and every next term is the least
  positive integer keeping the prefix extendable.
- A term is intrinsically impossible when its own digits already make completion impossible. This
  means either two equal digits `d` occur closer than positional distance `d + 1`, some digit
  occurrence has both potential partner positions at distance exactly `d + 1` inside the term and
  neither position contains `d`, a zero is forced to use the first digit of the next term as its
  partner (impossible because positive decimal numerals do not start with zero), or two digits are
  forced to require different values at the same future position. The second case includes isolated
  internal zeros such as in `101` and `102`; digits at the boundary are not otherwise ruled out,
  since a partner can lie in a neighboring term. These are exactly the local tests made by the OEIS
  PARI program when it calls a number impossible on its own.
-/

namespace OMA.S_oeis_a284516

/-- The decimal digits of `n`, most-significant digit first. -/
def digitList (n : ℕ) : List ℕ :=
  if n = 0 then [0] else (Nat.digits 10 n).reverse

/-- The number of decimal digits of `n`. -/
def digitCount (n : ℕ) : ℕ :=
  (digitList n).length

/-- The `j`-th decimal digit of `n`, most-significant digit first (or `0` outside the range). -/
def digitAt (n j : ℕ) : ℕ :=
  (digitList n).getD j 0

/-- The number of digits contributed by the terms before index `i`. -/
def priorDigitCount (f : ℕ → ℕ) (i : ℕ) : ℕ :=
  ((List.range i).map fun t => digitCount (f t)).sum

/-- The global concatenation position of digit `j` of the `i`-th term. -/
def digitPosition (f : ℕ → ℕ) (i j : ℕ) : ℕ :=
  priorDigitCount f i + j

/-- The nearest-other-occurrence condition for digit `j` of the `i`-th term. -/
def NearestDigitCorrect (f : ℕ → ℕ) (i j : ℕ) : Prop :=
  let d := digitAt (f i) j
  (∃ u v : ℕ, v < digitCount (f u) ∧ digitAt (f u) v = d ∧
      Nat.dist (digitPosition f i j) (digitPosition f u v) = d + 1) ∧
    ∀ u v : ℕ, v < digitCount (f u) → digitAt (f u) v = d →
      digitPosition f i j ≠ digitPosition f u v →
        d + 1 ≤ Nat.dist (digitPosition f i j) (digitPosition f u v)

/-- A positive injective integer sequence whose concatenated digits satisfy the spacing rule. -/
def Valid (f : ℕ → ℕ) : Prop :=
  Function.Injective f ∧ (∀ i : ℕ, 0 < f i) ∧
    ∀ i j : ℕ, j < digitCount (f i) → NearestDigitCorrect f i j

/-- The finite list `l` is the beginning of some valid sequence. -/
def Extendable (l : List ℕ) : Prop :=
  ∃ f : ℕ → ℕ, Valid f ∧ ∀ i < l.length, f i = l.getD i 0

/-- `terms k` is `[a 0, ..., a (k-1)]`: each term is least among those keeping the prefix
extendable. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => []
  | k + 1 => terms k ++ [sInf {m : ℕ | Extendable (terms k ++ [m])}]

/-- A284516, indexed from zero. -/
noncomputable def a (n : ℕ) : ℕ :=
  (terms (n + 1)).getD n 0

/-- A digit list already has two equal digits `d` closer than positional distance `d + 1`. -/
def HasCloseEqualPair (l : List ℕ) : Prop :=
  ∃ i j : ℕ, i < l.length ∧ j < l.length ∧ i < j ∧
    l.getD i 0 = l.getD j 0 ∧ j - i ≤ l.getD i 0

/-- At digit position `i`, both exact-distance partner positions lie inside the digit list and
both contain the wrong digit. If either partner position is outside the list, completion across the
boundary remains possible. -/
def ExactPartnersBlocked (l : List ℕ) (i : ℕ) : Prop :=
  let d := l.getD i 0
  d + 1 ≤ i ∧ i + (d + 1) < l.length ∧
    l.getD (i - (d + 1)) 0 ≠ d ∧ l.getD (i + (d + 1)) 0 ≠ d

/-- Some digit occurrence in the list has no possible exact-distance partner. -/
def HasBlockedDigit (l : List ℕ) : Prop :=
  ∃ i : ℕ, i < l.length ∧ ExactPartnersBlocked l i

/-- The occurrence at position `i` cannot use its left partner position (because that position is
inside the term and contains the wrong digit), so it forces a digit at its right partner position
beyond the end of the term. -/
def ForcesFutureDigit (l : List ℕ) (i : ℕ) : Prop :=
  let d := l.getD i 0
  d + 1 ≤ i ∧ l.getD (i - (d + 1)) 0 ≠ d ∧ l.length ≤ i + (d + 1)

/-- The zero-based offset after the end of `l` of the future digit forced at position `i`. -/
def forcedFutureOffset (l : List ℕ) (i : ℕ) : ℕ :=
  i + (l.getD i 0 + 1) - l.length

/-- A zero is forced into the first position after the term. Since terms are positive integers,
that position can never contain a leading zero. -/
def HasForcedFutureZero (l : List ℕ) : Prop :=
  ∃ i : ℕ, i < l.length ∧ ForcesFutureDigit l i ∧ l.getD i 0 = 0

/-- Two digit occurrences force different values at the same future position. -/
def HasConflictingFutureRequirements (l : List ℕ) : Prop :=
  ∃ i j : ℕ, i < l.length ∧ j < l.length ∧
    ForcesFutureDigit l i ∧ ForcesFutureDigit l j ∧
    forcedFutureOffset l i = forcedFutureOffset l j ∧ l.getD i 0 ≠ l.getD j 0

/-- The term's own decimal digits do not already make completion impossible. -/
def IntrinsicallyPossible (n : ℕ) : Prop :=
  ¬ HasCloseEqualPair (digitList n) ∧ ¬ HasBlockedDigit (digitList n) ∧
    ¬ HasForcedFutureZero (digitList n) ∧ ¬ HasConflictingFutureRequirements (digitList n)

/-- The conjecture: every intrinsically possible positive integer eventually appears. -/
theorem main : ∀ n : ℕ, 0 < n → IntrinsicallyPossible n → ∃ k : ℕ, a k = n := by
  sorry

end OMA.S_oeis_a284516
