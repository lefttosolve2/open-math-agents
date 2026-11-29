import Mathlib

/-!
# A293453: special Zumkeller numbers in every block of four

Source: https://oeis.org/A293453
Credit: @stoyanov-x

A positive integer `n` is Zumkeller when its positive divisors can be split
into two subcollections with equal sums.  A293453 lists the Zumkeller numbers
`n` for which `sigma(n) / 2` is itself Zumkeller.

The entry conjectures that any four consecutive Zumkeller numbers include at
least one term of A293453.  The statement below expresses consecutive terms by
their increasing order in the set of Zumkeller numbers, avoiding the need for
an explicit enumeration function.
-/

namespace OMA.S_oeis_a293453

/-- The sum of the positive divisors of `n`. -/
noncomputable def sigma (n : ℕ) : ℕ :=
  ∑ d ∈ Nat.divisors n, d

/-- A positive integer whose divisors split into two equal-sum subcollections. -/
def isZumkeller (n : ℕ) : Prop :=
  0 < n ∧ ∃ D ⊆ Nat.divisors n, 2 * (∑ d ∈ D, d) = sigma n

/-- A term of A293453: Zumkeller, with half its divisor sum also Zumkeller. -/
def isA293453 (n : ℕ) : Prop :=
  isZumkeller n ∧ isZumkeller (sigma n / 2)

/-- `b` is the next Zumkeller number after `a`. -/
def nextZumkeller (a b : ℕ) : Prop :=
  isZumkeller a ∧ isZumkeller b ∧ a < b ∧
    ∀ k : ℕ, a < k → k < b → ¬ isZumkeller k

/-- The four-consecutive-Zumkeller conjecture recorded in OEIS A293453. -/
theorem main :
    ∀ a b c d : ℕ,
      nextZumkeller a b → nextZumkeller b c → nextZumkeller c d →
        isA293453 a ∨ isA293453 b ∨ isA293453 c ∨ isA293453 d := by
  sorry

end OMA.S_oeis_a293453
