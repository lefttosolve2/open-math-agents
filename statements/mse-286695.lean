import Mathlib

/-!
# (x² + y²)/4 ≤ e^(x+y-2) in the first quadrant

The question asks to show that for all `(x, y)` in the first quadrant, `(x^2 + y^2)/4 ≤ e^{x+y-2}`.
Formalized here for real `x, y ≥ 0`.

Source: https://math.stackexchange.com/questions/286695
-/

namespace OMA.S_mse_286695

theorem main : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x ^ 2 + y ^ 2) / 4 ≤ Real.exp (x + y - 2) := by
  sorry

end OMA.S_mse_286695
