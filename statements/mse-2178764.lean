import Mathlib

/-!
# If x, y > 0 and x² + y³ ≥ x³ + y⁴ then x³ + y³ ≤ 2

The question asks: if `x, y > 0` and `x² + y³ ≥ x³ + y⁴`, prove that `x³ + y³ ≤ 2`.
Formalized here for real `x`, `y`.

Source: https://math.stackexchange.com/questions/2178764
-/

namespace OMA.S_mse_2178764

theorem main : ∀ x y : ℝ, 0 < x → 0 < y → x ^ 2 + y ^ 3 ≥ x ^ 3 + y ^ 4 → x ^ 3 + y ^ 3 ≤ 2 := by
  sorry

end OMA.S_mse_2178764
