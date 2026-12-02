import Mathlib

/-!
# e x ≤ e^x for all real x

The question asks for a proof that `e x ≤ e^x` for all real `x`.
Formalized here: for every real `x`, `Real.exp 1 * x ≤ Real.exp x`.

Source: https://math.stackexchange.com/questions/1263454
-/

namespace OMA.S_mse_1263454

theorem main : ∀ x : ℝ, Real.exp 1 * x ≤ Real.exp x := by
  sorry

end OMA.S_mse_1263454
