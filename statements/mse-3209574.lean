import Mathlib

/-!
# x² + xy + y² ≥ 0

The question asks how to prove inequalities like `x² + xy + y² ≥ 0`.
Formalized here: for real `x, y`, `0 ≤ x² + xy + y²`.

Source: https://math.stackexchange.com/questions/3209574
-/

namespace OMA.S_mse_3209574

theorem main : ∀ x y : ℝ, 0 ≤ x ^ 2 + x * y + y ^ 2 := by
  sorry

end OMA.S_mse_3209574
