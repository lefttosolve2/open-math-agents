import Mathlib

/-!
# |x + 1| > |x - 3| as a statement about distances

The question asks to solve `|x+1| > |x-3|`.
Formalized here: for real `x`, `|x + 1| > |x - 3|` iff `1 < x`.

Source: https://math.stackexchange.com/questions/389725
-/

namespace OMA.S_mse_389725

theorem main : ∀ x : ℝ, |x + 1| > |x - 3| ↔ 1 < x := by
  sorry

end OMA.S_mse_389725
