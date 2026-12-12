import Mathlib

/-!
# 3x + 2y ≤ 5 and x > 1 imply y < 1

The question asks how to prove that `3x + 2y ≤ 5` and `x > 1` give `y < 1`.
Formalized here: the implication for real `x, y`.

Source: https://math.stackexchange.com/questions/98665
-/

namespace OMA.S_mse_98665

theorem main : ∀ x y : ℝ, 3 * x + 2 * y ≤ 5 → 1 < x → y < 1 := by
  sorry

end OMA.S_mse_98665
