import Mathlib

/-!
# If x, y > 0 and x³ + y³ = x − y then x² + 4y² < 1

The question asks: given `x, y ∈ ℝ⁺` with `x³ + y³ = x − y`, prove `x² + 4y² < 1`.

Source: https://math.stackexchange.com/questions/3807049
-/

namespace OMA.S_mse_3807049

theorem main : ∀ x y : ℝ, 0 < x → 0 < y → x ^ 3 + y ^ 3 = x - y → x ^ 2 + 4 * y ^ 2 < 1 := by
  sorry

end OMA.S_mse_3807049
