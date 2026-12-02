import Mathlib

/-!
# 4x = y² + z² + 1 has no integer solution

The question asks for a proof that the equation `4x = y^2 + z^2 + 1` has no integer solution.
Formalized here: for all integers `x, y, z`, `4 * x ≠ y ^ 2 + z ^ 2 + 1`.

Source: https://math.stackexchange.com/questions/1137784
-/

namespace OMA.S_mse_1137784

theorem main : ∀ x y z : ℤ, 4 * x ≠ y ^ 2 + z ^ 2 + 1 := by
  sorry

end OMA.S_mse_1137784
