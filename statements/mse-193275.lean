import Mathlib

/-!
# x² + 5xy + 7y² ≥ 0

The question asks for a proof that `x² + 5xy + 7y² ≥ 0` for all real `x, y`.
Formalized here: as stated.

Source: https://math.stackexchange.com/questions/193275
-/

namespace OMA.S_mse_193275

theorem main : ∀ x y : ℝ, 0 ≤ x ^ 2 + 5 * x * y + 7 * y ^ 2 := by
  sorry

end OMA.S_mse_193275
