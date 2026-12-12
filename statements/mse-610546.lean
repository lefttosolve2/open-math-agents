import Mathlib

/-!
# Real roots of X^4 - 4X^2 - 21

The question asks to show that `X^4 - 4X^2 - 21` is solvable by radicals; its real roots are `±√7` (the others are `±i√3`).
Formalized here: for real `x`, `x^4 - 4x^2 - 21 = 0` iff `x = √7` or `x = -√7`.

Source: https://math.stackexchange.com/questions/610546
-/

namespace OMA.S_mse_610546

theorem main : ∀ x : ℝ, x ^ 4 - 4 * x ^ 2 - 21 = 0 ↔ (x = Real.sqrt 7 ∨ x = -Real.sqrt 7) := by
  sorry

end OMA.S_mse_610546
