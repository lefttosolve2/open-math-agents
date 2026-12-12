import Mathlib

/-!
# Solving 3x + 2 > 8

The question asks how to solve `3x + 2 > 8` without the usual order of operations.
Formalized here: for real `x`, `3x + 2 > 8` iff `x > 2`.

Source: https://math.stackexchange.com/questions/1320314
-/

namespace OMA.S_mse_1320314

theorem main : ∀ x : ℝ, 3 * x + 2 > 8 ↔ x > 2 := by
  sorry

end OMA.S_mse_1320314
