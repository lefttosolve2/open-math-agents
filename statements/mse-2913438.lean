import Mathlib

/-!
# Solving -|x| + 2 ≥ 8x

The question asks how to solve `-|x| + 2 ≥ 8x`.
Formalized here: the solution set is `x ≤ 2/9`.

Source: https://math.stackexchange.com/questions/2913438
-/

namespace OMA.S_mse_2913438

theorem main : ∀ x : ℝ, -|x| + 2 ≥ 8 * x ↔ x ≤ 2 / 9 := by
  sorry

end OMA.S_mse_2913438
