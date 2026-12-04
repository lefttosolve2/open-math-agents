import Mathlib

/-!
# x^2 + xy^2 + xyz^2 ≥ 4xyz - 4

The question asks to prove `x^2 + xy^2 + xyz^2 ≥ 4xyz - 4` for positive reals `x, y, z`.

Source: https://math.stackexchange.com/questions/2912672
-/

namespace OMA.S_mse_2912672

theorem main : ∀ x y z : ℝ, 0 < x → 0 < y → 0 < z → x ^ 2 + x * y ^ 2 + x * y * z ^ 2 ≥ 4 * x * y * z - 4 := by
  sorry

end OMA.S_mse_2912672
