import OMAStatements.S_mo_310173
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_310173.main := by
  intro n k A B U V hA hC
  let C : Matrix (Fin k) (Fin k) ℝ := 1 + V * B * A⁻¹ * U
  have ha := Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA)
  have hc := Matrix.mul_nonsing_inv C ((Matrix.isUnit_iff_isUnit_det C).mp hC)
  have h : (A + U * V * B) * A⁻¹ * U = U * C := by
    simp only [C, Matrix.add_mul, Matrix.mul_add, ha, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  apply Matrix.inv_eq_right_inv
  change (A + U * V * B) * (A⁻¹ - A⁻¹ * U * C⁻¹ * V * B * A⁻¹) = 1
  rw [Matrix.mul_sub]
  simp only [← Matrix.mul_assoc, h]
  rw [Matrix.mul_assoc U C, hc, Matrix.mul_one, Matrix.add_mul, ha]
  abel
