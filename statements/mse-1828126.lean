import Mathlib

/-!
# x² + y² + z² ≥ 35 if x + 3y + 5z ≥ 35

The question asks to show `x² + y² + z² ≥ 35` whenever `x + 3y + 5z ≥ 35`, with no other constraints.
Formalized here for real `x y z`.

Source: https://math.stackexchange.com/questions/1828126
-/

namespace OMA.S_mse_1828126

theorem main : ∀ x y z : ℝ, x + 3 * y + 5 * z ≥ 35 → x ^ 2 + y ^ 2 + z ^ 2 ≥ 35 := by
  sorry

end OMA.S_mse_1828126
