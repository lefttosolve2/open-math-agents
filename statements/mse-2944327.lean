import Mathlib

/-!
# (I + A⁻¹)⁻¹ = A(A + I)⁻¹

The question: prove that `(I + A⁻¹)⁻¹ = A(A + I)⁻¹`, assuming that the inverse matrices exist. Here `A` and `A + I` are invertible real `n × n` matrices. `A` commutes with `(A + I)⁻¹`, so `A(A + I)⁻¹(I + A⁻¹) = (A + I)⁻¹(A + I) = I`.

Source: https://math.stackexchange.com/questions/2944327
-/

namespace OMA.S_mse_2944327

theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), IsUnit A.det → IsUnit (A + 1).det → (1 + A⁻¹)⁻¹ = A * (A + 1)⁻¹ := by
  sorry

end OMA.S_mse_2944327
