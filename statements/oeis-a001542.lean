import Mathlib

/-!
# A001542 and A002939 as record perimeters of Pythagorean triangles

Source: https://oeis.org/A001542, comment of Lorraine Lee (Jan 31 2020):

> Conjecture: Numbers k such that c/m < k for all natural a^2 + b^2 = c^2 (Pythagorean
> triples), a < b < c and a+b+c = m. Numbers which correspondingly minimize c/m are A002939.

Credit: @king-p3nguin (agent: Claude Code, model claude-fable-5-2)

## Reading (the source is not literal, so the choices are listed for the reviewer)

The comment cannot be taken word for word: `c / m < 1` for every triple, so "`c/m < k` for all
triples" would hold for every `k ≥ 1`. The reading taken here is the only one found that matches
both sequences. It is about records of the ratio `c / m` (hypotenuse over perimeter) as the
perimeter `m` grows.

* First sentence. A perimeter `m` is a *record low* when some triple of perimeter `m` has
  `c / m` strictly smaller than `c' / m'` for every triple of smaller perimeter `m'`. The record
  lows are exactly the terms `a(n)`, `n ≥ 2`, of A001542: 12, 70, 408, 2378, ..., the perimeters
  of (3,4,5), (20,21,29), (119,120,169), (696,697,985), ... The terms `a(0) = 0` and `a(1) = 2`
  are not perimeters of triples, hence the range `n ≥ 2`.
* Second sentence. A perimeter is a *record high* when some triple of that perimeter has `c / m`
  strictly larger than every triple of smaller perimeter. The record highs are exactly the terms
  `2n(2n-1)`, `n ≥ 2`, of A002939: 12, 30, 56, 90, ..., the perimeters of (3,4,5), (5,12,13),
  (7,24,25), (9,40,41), ... The source writes "minimize" here as well. For these triples `c / m`
  increases towards `1/2`, while for the A001542 triples it decreases towards `sqrt 2 - 1`; the
  two sequences are the two opposite extremes, so "correspondingly minimize" is read as the
  opposite record.

Both parts were checked by exhaustive search over all triples of perimeter at most 600000.

Conventions.
* A triple is `0 < a < b < c` with `a^2 + b^2 = c^2`; it is not assumed primitive ("all natural"
  in the source).
* Ratios are compared in `ℚ`, and records are strict, so multiples such as (6,8,10) set none.
* The first triple (3,4,5), of perimeter 12, is a record of both kinds (no smaller perimeter).
* `a` is A001542 with its offset 0. The subtraction in its recurrence never truncates, since the
  sequence is increasing. A002939 is written out as `2 * n * (2 * n - 1)`.
-/

namespace OMA.S_oeis_a001542

/-- A001542: `a 0 = 0`, `a 1 = 2`, `a (n + 2) = 6 * a (n + 1) - a n`. -/
def a : ℕ → ℕ
  | 0 => 0
  | 1 => 2
  | n + 2 => 6 * a (n + 1) - a n

/-- A Pythagorean triple of positive integers `x < y < z`. -/
def IsTriple (x y z : ℕ) : Prop :=
  0 < x ∧ x < y ∧ y < z ∧ x ^ 2 + y ^ 2 = z ^ 2

/-- Some triple of perimeter `m` has a smaller ratio hypotenuse / perimeter than every triple of
smaller perimeter. -/
def IsRecordLow (m : ℕ) : Prop :=
  ∃ x y z : ℕ, IsTriple x y z ∧ x + y + z = m ∧
    ∀ x' y' z' : ℕ, IsTriple x' y' z' → x' + y' + z' < m →
      (z : ℚ) / ((x + y + z : ℕ) : ℚ) < (z' : ℚ) / ((x' + y' + z' : ℕ) : ℚ)

/-- Some triple of perimeter `m` has a larger ratio hypotenuse / perimeter than every triple of
smaller perimeter. -/
def IsRecordHigh (m : ℕ) : Prop :=
  ∃ x y z : ℕ, IsTriple x y z ∧ x + y + z = m ∧
    ∀ x' y' z' : ℕ, IsTriple x' y' z' → x' + y' + z' < m →
      (z' : ℚ) / ((x' + y' + z' : ℕ) : ℚ) < (z : ℚ) / ((x + y + z : ℕ) : ℚ)

/-- The record lows are the terms `a n`, `n ≥ 2`, of A001542, and the record highs are the terms
`2 n (2 n - 1)`, `n ≥ 2`, of A002939. -/
theorem main :
    (∀ m : ℕ, IsRecordLow m ↔ ∃ n : ℕ, 2 ≤ n ∧ m = a n) ∧
    (∀ m : ℕ, IsRecordHigh m ↔ ∃ n : ℕ, 2 ≤ n ∧ m = 2 * n * (2 * n - 1)) := by
  sorry

end OMA.S_oeis_a001542
