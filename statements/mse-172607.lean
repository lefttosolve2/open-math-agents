import Mathlib

/-!
# (r sin A cos A)^2 + (r sin A sin A)^2 + (r cos A)^2 = r^2

The question asks for a proof that `(r sin A cos A)^2 + (r sin A sin A)^2 + (r cos A)^2 = r^2`.
Formalized here: for all real `r` and `A`, that identity.

Source: https://math.stackexchange.com/questions/172607
-/

namespace OMA.S_mse_172607

theorem main : ∀ r A : ℝ, (r * Real.sin A * Real.cos A) ^ 2 + (r * Real.sin A * Real.sin A) ^ 2 + (r * Real.cos A) ^ 2 = r ^ 2 := by
  sorry

end OMA.S_mse_172607
