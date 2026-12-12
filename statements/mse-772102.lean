import Mathlib

/-!
# ln x ≤ x - 1

The question asks for a proof that `ln x ≤ x - 1`.
Formalized here: for every real `x > 0`, `log x ≤ x - 1`.

Source: https://math.stackexchange.com/questions/772102
-/

namespace OMA.S_mse_772102

theorem main : ∀ x : ℝ, 0 < x → Real.log x ≤ x - 1 := by
  sorry

end OMA.S_mse_772102
