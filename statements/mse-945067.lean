import Mathlib

/-!
# e^x + e^y ≤ e^(x+y) does not hold for all x, y

The question asks whether an inequality like `e^x + e^y ≤ e^(x+y)` holds. It fails in general (take `x = y = 0`).
Formalized here: the inequality does not hold for all real `x, y`.

Source: https://math.stackexchange.com/questions/945067
-/

namespace OMA.S_mse_945067

theorem main : ¬ ∀ x y : ℝ, Real.exp x + Real.exp y ≤ Real.exp (x + y) := by
  sorry

end OMA.S_mse_945067
