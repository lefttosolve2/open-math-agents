import Mathlib

/-!
# sin(A + B) sin(A - B) = sin^2 A - sin^2 B

The question asks how to verify `sin(A+B) sin(A-B) = sin^2 A - sin^2 B`.
Formalized here: the identity for all real `A, B`.

Source: https://math.stackexchange.com/questions/175143
-/

namespace OMA.S_mse_175143

theorem main : ∀ A B : ℝ, Real.sin (A + B) * Real.sin (A - B) = Real.sin A ^ 2 - Real.sin B ^ 2 := by
  sorry

end OMA.S_mse_175143
