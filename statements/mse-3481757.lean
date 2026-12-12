import Mathlib

/-!
# x⁴ + 2x²y² + y⁴ ≥ 2xy³ for real x, y

The question asks to prove `x⁴ + 2x²y² + y⁴ ≥ 2xy³` for real numbers `x, y`.

Source: https://math.stackexchange.com/questions/3481757
-/

namespace OMA.S_mse_3481757

theorem main : ∀ x y : ℝ, x ^ 4 + 2 * x ^ 2 * y ^ 2 + y ^ 4 ≥ 2 * x * y ^ 3 := by
  sorry

end OMA.S_mse_3481757
