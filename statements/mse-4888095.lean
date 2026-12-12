import Mathlib

/-!
# |x − y| < 1 implies |x| < |y| + 1

The question asks to prove that if `|x − y| < 1` then `|x| < |y| + 1`.
Formalized here for real `x` and `y`.

Source: https://math.stackexchange.com/questions/4888095
-/

namespace OMA.S_mse_4888095

theorem main : ∀ x y : ℝ, |x - y| < 1 → |x| < |y| + 1 := by
  sorry

end OMA.S_mse_4888095
