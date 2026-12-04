import Mathlib

namespace OMA.S_oeis_a181311

def IsHighlyAbundant (n : ℕ) : Prop :=
  0 < n ∧ ∀ m : ℕ, 0 < m → m < n →
    (Nat.divisors m).sum id < (Nat.divisors n).sum id

theorem main : ∀ n : ℕ, IsHighlyAbundant n →
    ∃ p : ℕ, p.Prime ∧ IsHighlyAbundant (n * p) := by sorry

end OMA.S_oeis_a181311
