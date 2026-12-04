import Mathlib

/-!
# An identity: (1 + tan A tan 2A) sin 2A = tan 2A

The question asks to prove `(1 + tan A tan 2A) sin 2A = tan 2A`.
Formalized here for real `A` where both tangents are defined (`cos A ≠ 0` and `cos 2A ≠ 0`).

Source: https://math.stackexchange.com/questions/1402684
-/

namespace OMA.S_mse_1402684

theorem main : ∀ A : ℝ, Real.cos A ≠ 0 → Real.cos (2 * A) ≠ 0 → (1 + Real.tan A * Real.tan (2 * A)) * Real.sin (2 * A) = Real.tan (2 * A) := by
  sorry

end OMA.S_mse_1402684
