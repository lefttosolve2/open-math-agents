import Mathlib

/-!
# |x| + |y| ≤ 1 implies |1 − x| + |1 − y| ≥ 1

The question asks to prove that `|x| + |y| ≤ 1` implies `|1 − x| + |1 − y| ≥ 1`.
Formalized here for real `x, y`.

Source: https://math.stackexchange.com/questions/4780628
-/

namespace OMA.S_mse_4780628

theorem main : ∀ x y : ℝ, |x| + |y| ≤ 1 → |1 - x| + |1 - y| ≥ 1 := by
  sorry

end OMA.S_mse_4780628
