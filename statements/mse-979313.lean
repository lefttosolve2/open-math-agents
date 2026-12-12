import Mathlib

/-!
# x⁴y² + x² + 2x³y + 6x²y + 8 ≤ 0 ⟹ x ≥ −1/6

The question: show that if `x, y` are real and `x⁴y² + x² + 2x³y + 6x²y + 8 ≤ 0` then `x ≥ −1/6`.

Source: https://math.stackexchange.com/questions/979313
-/

namespace OMA.S_mse_979313

theorem main : ∀ x y : ℝ, x ^ 4 * y ^ 2 + x ^ 2 + 2 * x ^ 3 * y + 6 * x ^ 2 * y + 8 ≤ 0 → x ≥ -1 / 6 := by
  sorry

end OMA.S_mse_979313
