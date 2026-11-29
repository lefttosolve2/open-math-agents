import Mathlib

/-!
# Consecutive primes whose final decimal digits differ by six

Source: https://oeis.org/A129812
Credit: @stoyanov-x

The sequence lists the smaller member `p` of each pair of consecutive primes
for which the absolute difference of the final decimal digits is six.
-/

namespace OMA.S_oeis_a129812

/-- The least prime strictly larger than `p`. -/
noncomputable def nextPrime (p : ℕ) : ℕ :=
  sInf {q : ℕ | p < q ∧ q.Prime}

/-- `p` is the smaller member of a consecutive prime pair whose last decimal
digits differ by six. -/
def isTerm (p : ℕ) : Prop :=
  p.Prime ∧
    Int.natAbs ((p % 10 : ℤ) - (nextPrime p % 10 : ℤ)) = 6

/-- **OEIS A129812 conjecture.** There are infinitely many such pairs. -/
theorem main : Set.Infinite {p : ℕ | isTerm p} := by
  sorry

end OMA.S_oeis_a129812
