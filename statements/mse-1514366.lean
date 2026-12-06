import Mathlib

/-!
# If A + B is invertible then A(A+B)⁻¹B = B(A+B)⁻¹A

The question: for square matrices `A, B` with `A + B` nonsingular, prove `A(A+B)⁻¹B = B(A+B)⁻¹A`. Stated for real `n × n` matrices, nonsingularity as `det(A + B)` a unit. Writing `A = (A + B) − B` on the left and `A = (A + B) − B` on the right, both sides equal `B − B(A+B)⁻¹B`.

Source: https://math.stackexchange.com/questions/1514366
-/

namespace OMA.S_mse_1514366

theorem main : ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ), IsUnit (A + B).det → A * (A + B)⁻¹ * B = B * (A + B)⁻¹ * A := by
  sorry

end OMA.S_mse_1514366
