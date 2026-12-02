import Mathlib

/-!
# x^8 + x^6 - 4x^4 + x^2 + 1 is nonnegative

The question asks for a proof that `x^8 + x^6 - 4x^4 + x^2 + 1 ≥ 0` for all `x`.
Formalized here: for every real `x`, that inequality.

Source: https://math.stackexchange.com/questions/2035806
-/

namespace OMA.S_mse_2035806

theorem main : ∀ x : ℝ, 0 ≤ x ^ 8 + x ^ 6 - 4 * x ^ 4 + x ^ 2 + 1 := by
  sorry

end OMA.S_mse_2035806
