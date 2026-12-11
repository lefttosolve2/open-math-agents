import Mathlib

/-!
# Solving 2x + 1 > 10

The question asks how to solve the linear inequality `2x + 1 > 10`.
Formalized here as an equivalence with `x > 9/2`.

Source: https://math.stackexchange.com/questions/913114
-/

namespace OMA.S_mse_913114

theorem main : ∀ x : ℝ, 2 * x + 1 > 10 ↔ x > 9 / 2 := by
  sorry

end OMA.S_mse_913114
