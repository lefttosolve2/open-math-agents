import Mathlib

/-!
# For rational 1 < a < 2 there is a rational b with a < b^2 < 2

The question asks: for rational `a` with `1 < a < 2`, prove there is a rational `b` with `a < b^2 < 2`.

Source: https://math.stackexchange.com/questions/1580968
-/

namespace OMA.S_mse_1580968

theorem main : ∀ a : ℚ, 1 < a → a < 2 → ∃ b : ℚ, a < b ^ 2 ∧ b ^ 2 < 2 := by
  sorry

end OMA.S_mse_1580968
