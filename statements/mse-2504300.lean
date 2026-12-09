import Mathlib

/-!
# a₁ = a₂ = 1, aₙ = (aₙ₋₁ + 2/aₙ₋₂)/2 gives 1 ≤ aₙ ≤ 2

The question: suppose `a₁ = 1 = a₂` and `aₙ = ½(aₙ₋₁ + 2/aₙ₋₂)` for `n ≥ 3`; prove `1 ≤ aₙ ≤ 2` for all `n ≥ 1`. Strong induction: if `1 ≤ aₙ₋₁, aₙ₋₂ ≤ 2` then `1 ≤ 2/aₙ₋₂ ≤ 2`, so the average lies in `[1, 2]`.

Source: https://math.stackexchange.com/questions/2504300
-/

namespace OMA.S_mse_2504300

theorem main : ∀ a : ℕ → ℝ, a 1 = 1 → a 2 = 1 → (∀ n, 3 ≤ n → a n = (a (n - 1) + 2 / a (n - 2)) / 2) → ∀ n, 1 ≤ n → 1 ≤ a n ∧ a n ≤ 2 := by
  sorry

end OMA.S_mse_2504300
