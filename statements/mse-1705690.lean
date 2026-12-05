import Mathlib

/-!
# If e < y < x then x^y < y^x

The question asks: assuming `e < y < x`, prove that `x^y < y^x`.
Formalized here for real `x`, `y` with real powers.

Source: https://math.stackexchange.com/questions/1705690
-/

namespace OMA.S_mse_1705690

theorem main : ∀ x y : ℝ, Real.exp 1 < y → y < x → x ^ y < y ^ x := by
  sorry

end OMA.S_mse_1705690
