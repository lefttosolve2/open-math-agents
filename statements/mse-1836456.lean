import Mathlib

/-!
# (x² + y²)/4 ≤ e^{x+y−2} for x, y ≥ 0

The question asks to prove that for any real `x, y ≥ 0`, `(x² + y²)/4 ≤ e^{x+y−2}`.

Source: https://math.stackexchange.com/questions/1836456
-/

namespace OMA.S_mse_1836456

theorem main : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x ^ 2 + y ^ 2) / 4 ≤ Real.exp (x + y - 2) := by
  sorry

end OMA.S_mse_1836456
