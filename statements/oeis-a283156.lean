import Mathlib

namespace OMA.S_oeis_a283156

/-- The aliquot sum, i.e. the sum of the positive proper divisors. -/
def s (n : ℕ) : ℕ := ∑ d ∈ n.properDivisors, d

/-- The stronger Goldbach statement as written in the entry's comment on odd
aliquot sums. -/
theorem main :
    ∀ n : ℕ, Odd n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
      n = s (p * q) ∧ n = p + q + 1 := by
  sorry

end OMA.S_oeis_a283156
