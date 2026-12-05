import Mathlib

/-!
# x² − 4xy + 3y² = 0 iff x = y or x = 3y

The question: solve the quadratic equation in two variables `x² − 4xy + 3y² = 0`. Answer (over the reals): exactly the pairs with `x = y` or `x = 3y`.

Source: https://math.stackexchange.com/questions/2838077
-/

namespace OMA.S_mse_2838077

theorem main : ∀ x y : ℝ, x ^ 2 - 4 * x * y + 3 * y ^ 2 = 0 ↔ x = y ∨ x = 3 * y := by
  sorry

end OMA.S_mse_2838077
