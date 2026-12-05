import Mathlib

/-!
# x + y + z = 1 ⟹ x² + y² + z² + 3xyz ≥ 4/9

The question: let `x, y, z` be positive real numbers such that `x + y + z = 1`; prove that `x² + y² + z² + 3xyz ≥ 4/9`.

Source: https://math.stackexchange.com/questions/2884284
-/

namespace OMA.S_mse_2884284

theorem main : ∀ x y z : ℝ, 0 < x → 0 < y → 0 < z → x + y + z = 1 → x ^ 2 + y ^ 2 + z ^ 2 + 3 * x * y * z ≥ 4 / 9 := by
  sorry

end OMA.S_mse_2884284
