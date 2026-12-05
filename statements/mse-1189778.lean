import Mathlib

/-!
# (x + y + 1)² + 5x + 7y + 10 + y² = 0 ⟹ −5 ≤ x + y ≤ −2

The question asks: for `x, y ∈ ℝ` such that `(x + y + 1)² + 5x + 7y + 10 + y² = 0`, show that `−5 ≤ x + y ≤ −2`.

Source: https://math.stackexchange.com/questions/1189778
-/

namespace OMA.S_mse_1189778

theorem main : ∀ x y : ℝ, (x + y + 1) ^ 2 + 5 * x + 7 * y + 10 + y ^ 2 = 0 → -5 ≤ x + y ∧ x + y ≤ -2 := by
  sorry

end OMA.S_mse_1189778
