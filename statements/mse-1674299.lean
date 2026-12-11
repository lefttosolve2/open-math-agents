import Mathlib

/-!
# x^2 + xy^2 + xyz^2 >= 4xyz - 4

The question asks to show `x^2 + xy^2 + xyz^2 ≥ 4xyz - 4` for positive reals `x, y, z`.
Formalized here for real `x, y, z > 0`.

Source: https://math.stackexchange.com/questions/1674299
-/

namespace OMA.S_mse_1674299

theorem main : ∀ x y z : ℝ, 0 < x → 0 < y → 0 < z → 4 * x * y * z - 4 ≤ x ^ 2 + x * y ^ 2 + x * y * z ^ 2 := by
  sorry

end OMA.S_mse_1674299
