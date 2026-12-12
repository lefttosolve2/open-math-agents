import Mathlib

/-!
# If A, B, A + B are invertible, so is A⁻¹ + B⁻¹, with inverse A(A + B)⁻¹B

The question: if `A`, `B` and `A + B` are invertible `n × n` matrices, prove that `A⁻¹ + B⁻¹` is invertible with inverse `A(A + B)⁻¹B`. Stated for real matrices, invertibility read as a unit determinant. Here `A(A + B)⁻¹B(A⁻¹ + B⁻¹) = A(A + B)⁻¹(BA⁻¹ + 1) = A(A + B)⁻¹(A + B)A⁻¹ = 1`.

Source: https://math.stackexchange.com/questions/1505628
-/

namespace OMA.S_mse_1505628

theorem main : ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ), IsUnit A.det → IsUnit B.det → IsUnit (A + B).det → IsUnit (A⁻¹ + B⁻¹).det ∧ (A⁻¹ + B⁻¹)⁻¹ = A * (A + B)⁻¹ * B := by
  sorry

end OMA.S_mse_1505628
