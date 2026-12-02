import Mathlib

/-!
# Combining |u - 3| < 1/3 and |v - 3| < 2/3

The question asks for a proof that if `|u - 3| < 1/3` and `|v - 3| < 2/3`, then `|v - u| < 1`.
Formalized here: for real `u, v` with those hypotheses, `|v - u| < 1`.

Source: https://math.stackexchange.com/questions/1768319
-/

namespace OMA.S_mse_1768319

theorem main : ∀ u v : ℝ, |u - 3| < 1 / 3 → |v - 3| < 2 / 3 → |v - u| < 1 := by
  sorry

end OMA.S_mse_1768319
