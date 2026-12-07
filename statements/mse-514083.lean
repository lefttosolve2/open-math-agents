import Mathlib

/-!
# The sequence a₁ = 1, a₂ = 2, aₙ = (aₙ₋₁ + aₙ₋₂)/2 is Cauchy

The question: `a₁ = 1`, `a₂ = 2`, `aₙ = (aₙ₋₁ + aₙ₋₂)/2`; show the sequence is Cauchy. Indexed from `0` here (`a 0 = 1`, `a 1 = 2`). By induction `a(n+1) − a(n) = (−1/2)ⁿ`, so consecutive terms are within `(1/2)ⁿ`, a geometric bound.

Source: https://math.stackexchange.com/questions/514083
-/

namespace OMA.S_mse_514083

theorem main : ∀ a : ℕ → ℝ, a 0 = 1 → a 1 = 2 → (∀ n, a (n + 2) = (a (n + 1) + a n) / 2) → CauchySeq a := by
  sorry

end OMA.S_mse_514083
