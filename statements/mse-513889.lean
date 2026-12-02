import Mathlib

/-!
# Solve the inequality |x^2 - 2| < 1

The question asks how to solve `|x^2 - 2| < 1`.
Formalized here: the solution set is `1 < x < √3` or `-√3 < x < -1`.

Source: https://math.stackexchange.com/questions/513889
-/

namespace OMA.S_mse_513889

theorem main : ∀ x : ℝ, |x ^ 2 - 2| < 1 ↔ ((1 < x ∧ x < Real.sqrt 3) ∨ (-Real.sqrt 3 < x ∧ x < -1)) := by
  sorry

end OMA.S_mse_513889
