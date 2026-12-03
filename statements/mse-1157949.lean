import Mathlib

/-!
# m + 4/m² ≥ 3

The question asks for a proof that `m + 4/m² ≥ 3`.
Formalized here: for positive real `m`.

Source: https://math.stackexchange.com/questions/1157949
-/

namespace OMA.S_mse_1157949

theorem main : ∀ m : ℝ, 0 < m → 3 ≤ m + 4 / m ^ 2 := by
  sorry

end OMA.S_mse_1157949
