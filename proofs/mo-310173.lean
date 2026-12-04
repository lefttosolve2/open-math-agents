import OMAStatements.S_mo_310173
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_310173.main := by
  intro n k A B U V hA hS
  have hA' : A * A⁻¹ = 1 :=
    Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA)
  have hS' : (1 + V * B * A⁻¹ * U) * (1 + V * B * A⁻¹ * U)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hS)
  apply Matrix.inv_eq_right_inv
  generalize A⁻¹ = Ai at hA' hS' ⊢
  generalize (1 + V * B * Ai * U)⁻¹ = S at hS' ⊢
  have h2 : V * B * Ai * U * S = 1 - S := by
    rw [eq_sub_iff_add_eq', ← hS', Matrix.add_mul, Matrix.one_mul]
  calc (A + U * V * B) * (Ai - Ai * U * S * V * B * Ai)
      = A * Ai - A * Ai * U * S * V * B * Ai + U * V * B * Ai
          - U * (V * B * Ai * U * S) * V * B * Ai := by
        simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_assoc]
        abel
    _ = 1 := by
        rw [hA', h2]
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, Matrix.one_mul,
          Matrix.mul_one]
        abel
