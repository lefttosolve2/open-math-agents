import Mathlib

/-!
# (x²+1)(y²+1)(z²+1)/(xyz) ≥ 8 for positive reals

The question asks to show that `(x² + 1)(y² + 1)(z² + 1)/(xyz) ≥ 8` for positive real numbers `x, y, z`.

Source: https://math.stackexchange.com/questions/3913377
-/

namespace OMA.S_mse_3913377

theorem main : ∀ x y z : ℝ, 0 < x → 0 < y → 0 < z → (x ^ 2 + 1) * (y ^ 2 + 1) * (z ^ 2 + 1) / (x * y * z) ≥ 8 := by
  sorry

end OMA.S_mse_3913377
