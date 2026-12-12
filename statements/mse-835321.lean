import Mathlib

/-!
# a₁ = 1, a₂ = 3, aₙ = aₙ₋₁ + aₙ₋₂ gives aₙ < (7/4)ⁿ

The question: let `a₁ = 1`, `a₂ = 3`, and `aₙ = aₙ₋₁ + aₙ₋₂` for `n ≥ 3`. Show that `aₙ < (7/4)ⁿ` for all `n ≥ 1`. Stated for a real sequence indexed from `1`. Strong induction: `aₙ₊₂ < (7/4)ⁿ⁺¹ + (7/4)ⁿ = (7/4)ⁿ · 11/4 < (7/4)ⁿ · 49/16 = (7/4)ⁿ⁺²`.

Source: https://math.stackexchange.com/questions/835321
-/

namespace OMA.S_mse_835321

theorem main : ∀ a : ℕ → ℝ, a 1 = 1 → a 2 = 3 → (∀ n, 1 ≤ n → a (n + 2) = a (n + 1) + a n) → ∀ n, 1 ≤ n → a n < (7 / 4) ^ n := by
  sorry

end OMA.S_mse_835321
