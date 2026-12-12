import Mathlib

/-!
# e^x = x has no real solution

The question asks how to solve `e^x = x`. There is no real solution.
Formalized here: `e^x ≠ x` for every real `x`.

Source: https://math.stackexchange.com/questions/909301
-/

namespace OMA.S_mse_909301

theorem main : ∀ x : ℝ, Real.exp x ≠ x := by
  sorry

end OMA.S_mse_909301
