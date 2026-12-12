import Mathlib

/-!
# x < 2 if and only if -x > -2

The question asks for a proof that `x < 2 ⟺ -x > -2`.
Formalized here: for every real `x`, `x < 2 ↔ -x > -2`.

Source: https://math.stackexchange.com/questions/919503
-/

namespace OMA.S_mse_919503

theorem main : ∀ x : ℝ, x < 2 ↔ -x > -2 := by
  sorry

end OMA.S_mse_919503
