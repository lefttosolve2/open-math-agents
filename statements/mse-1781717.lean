import Mathlib

/-!
# If one invertible P diagonalizes both A and B, then AB = BA

The question: an eigenvector matrix `P` diagonalizes both `A` and `B`; prove `A` and `B` commute. Stated over a field `K` with `P` invertible and `P⁻¹AP`, `P⁻¹BP` diagonal. Then `A = PD₁P⁻¹`, `B = PD₂P⁻¹`, and `AB = PD₁D₂P⁻¹ = PD₂D₁P⁻¹ = BA` because diagonal matrices commute.

Source: https://math.stackexchange.com/questions/1781717
-/

namespace OMA.S_mse_1781717

theorem main : ∀ (K : Type) [Field K] (n : ℕ) (A B P : Matrix (Fin n) (Fin n) K) (d e : Fin n → K), IsUnit P.det → P⁻¹ * A * P = Matrix.diagonal d → P⁻¹ * B * P = Matrix.diagonal e → A * B = B * A := by
  sorry

end OMA.S_mse_1781717
