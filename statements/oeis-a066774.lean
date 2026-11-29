import Mathlib

/-!
# Infinitely many adjacent terms of A066774 that differ by two

Source: https://oeis.org/A066774
Credit: @stoyanov-x

OEIS A066728 counts divisors below `n` of `n * (n + 2)`, equivalently
`ceil(d(n * (n + 2)) / 2) - 1`, where `d` is the divisor-counting function.
OEIS A066774 consists of the `n` for which this count is three.
-/

namespace OMA.S_oeis_a066774

/-- OEIS A066728, using its divisor-count formula. -/
def count (n : ℕ) : ℕ :=
  ((n * (n + 2)).divisors.card + 1) / 2 - 1

/-- The defining predicate of OEIS A066774. -/
def isMember (n : ℕ) : Prop :=
  count n = 3

/-- OEIS A066774, enumerated increasingly. -/
noncomputable def a (k : ℕ) : ℕ :=
  by
    classical
    exact Nat.nth isMember k

/-- **OEIS A066774 conjecture.** Infinitely many adjacent entries of the
sequence differ by two. -/
theorem main :
    Set.Infinite {k : ℕ | a (k + 1) = a k + 2} := by
  sorry

end OMA.S_oeis_a066774
