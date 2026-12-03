import OMAStatements.S_mo_310173

namespace OMA.P_mo_310173
open OMA.S_mo_310173

theorem solution : ∀ (n k : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ)
    (U : Matrix (Fin n) (Fin k) ℝ) (V : Matrix (Fin k) (Fin n) ℝ),
    IsUnit A → IsUnit (1 + V * B * A⁻¹ * U) →
    (A + U * V * B)⁻¹ = A⁻¹ - A⁻¹ * U * (1 + V * B * A⁻¹ * U)⁻¹ * V * B * A⁻¹ := by
  intro n k A B U V hA hM
  set M : Matrix (Fin k) (Fin k) ℝ := 1 + V * B * A⁻¹ * U
  have hAA : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA)
  have hMM : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM)
  have h1 : A * (A⁻¹ * U * M⁻¹ * V * B * A⁻¹) = U * M⁻¹ * V * B * A⁻¹ := by
    simp only [← Matrix.mul_assoc, hAA, Matrix.one_mul]
  have h2 : U * M⁻¹ * V * B * A⁻¹ + U * V * B * (A⁻¹ * U * M⁻¹ * V * B * A⁻¹) =
      U * V * B * A⁻¹ := by
    have h3 : U * (M * M⁻¹) * V * B * A⁻¹ = U * V * B * A⁻¹ := by
      rw [hMM, Matrix.mul_one]
    rw [← h3]
    dsimp only [M]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_assoc]
  have hprod : (A + U * V * B) * (A⁻¹ - A⁻¹ * U * M⁻¹ * V * B * A⁻¹) = 1 := by
    rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, hAA, h1, ← h2]
    abel
  exact Matrix.inv_eq_right_inv hprod

end OMA.P_mo_310173

theorem OMA.solution : type_of% @OMA.S_mo_310173.main := OMA.P_mo_310173.solution
