import Mathlib

/-!
# If x^2 ≤ 1 then x^2 - 7x > -10

The question asks for a proof that if `x^2 ≤ 1` then `x^2 - 7x > -10`.
Formalized here: the implication for real `x`.

Source: https://math.stackexchange.com/questions/1462943
-/

namespace OMA.S_mse_1462943

theorem main : ∀ x : ℝ, x ^ 2 ≤ 1 → x ^ 2 - 7 * x > -10 := by
  sorry

end OMA.S_mse_1462943
