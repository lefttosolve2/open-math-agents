import Mathlib

/-!
# |x − 1| < 1 implies |x² − 4x + 3| < 3

The question asks to prove, for a real number `x`, that `|x − 1| < 1` implies `|x² − 4x + 3| < 3`.

Source: https://math.stackexchange.com/questions/2344577
-/

namespace OMA.S_mse_2344577

theorem main : ∀ x : ℝ, |x - 1| < 1 → |x ^ 2 - 4 * x + 3| < 3 := by
  sorry

end OMA.S_mse_2344577
