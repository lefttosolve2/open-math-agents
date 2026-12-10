import Mathlib

/-!
# sin(3π/2 - x) = -cos x

The question asks for a proof that `sin(3π/2 - x) = -cos(x)`.
Formalized here: for every real `x`, `Real.sin (3 * Real.pi / 2 - x) = - Real.cos x`.

Source: https://math.stackexchange.com/questions/801755
-/

namespace OMA.S_mse_801755

theorem main : ∀ x : ℝ, Real.sin (3 * Real.pi / 2 - x) = - Real.cos x := by
  sorry

end OMA.S_mse_801755
