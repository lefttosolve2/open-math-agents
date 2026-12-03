import Mathlib

/-!
# x²/(x-1) = x + 1/(x-1) + 1

The question asks how to show `x²/(x-1)` simplifies to `x + 1/(x-1) + 1`.
Formalized here for real `x ≠ 1`.

Source: https://math.stackexchange.com/questions/278481
-/

namespace OMA.S_mse_278481

theorem main : ∀ x : ℝ, x ≠ 1 → x ^ 2 / (x - 1) = x + 1 / (x - 1) + 1 := by
  sorry

end OMA.S_mse_278481
