import Mathlib

/-!
# (x + y)⁴ ≤ 8(x⁴ + y⁴)

The question asks to prove that `(x + y)⁴ ≤ 8(x⁴ + y⁴)`.
Formalized here for real `x`, `y`.

Source: https://math.stackexchange.com/questions/1910948
-/

namespace OMA.S_mse_1910948

theorem main : ∀ x y : ℝ, (x + y) ^ 4 ≤ 8 * (x ^ 4 + y ^ 4) := by
  sorry

end OMA.S_mse_1910948
