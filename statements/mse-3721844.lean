import Mathlib

/-!
# a^2 - 2a + 17 > 0 for all real a

The question asks how to prove that `a^2 - 2a + 17 > 0` for real `a`.
Formalized here: the inequality for every real `a`.

Source: https://math.stackexchange.com/questions/3721844
-/

namespace OMA.S_mse_3721844

theorem main : ∀ a : ℝ, 0 < a ^ 2 - 2 * a + 17 := by
  sorry

end OMA.S_mse_3721844
