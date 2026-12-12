import Mathlib

/-!
# If |x| < 4 then |x² − 2x + 3| < 27

The question asks to show that if `|x| < 4` then `|x² − 2x + 3| < 27`.
Formalized here for real `x`.

Source: https://math.stackexchange.com/questions/1066540
-/

namespace OMA.S_mse_1066540

theorem main : ∀ x : ℝ, |x| < 4 → |x ^ 2 - 2 * x + 3| < 27 := by
  sorry

end OMA.S_mse_1066540
