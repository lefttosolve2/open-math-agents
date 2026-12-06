import OMAStatements.S_mse_2504965
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2504965.main := by
  intro n A hA
  have hd : IsUnit (A + 1).det := (Matrix.isUnit_iff_isUnit_det _).mp hA
  have h1 : (A + 1) * (A + 1)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hd
  have h2 : (A + 1)⁻¹ * (A + 1) = 1 := Matrix.nonsing_inv_mul _ hd
  have hc : (1 - A) * (A + 1) = (A + 1) * (1 - A) := by noncomm_ring
  calc (A + 1)⁻¹ * (1 - A) = (A + 1)⁻¹ * (1 - A) * ((A + 1) * (A + 1)⁻¹) := by rw [h1, Matrix.mul_one]
    _ = (A + 1)⁻¹ * ((1 - A) * (A + 1)) * (A + 1)⁻¹ := by simp only [Matrix.mul_assoc]
    _ = (A + 1)⁻¹ * ((A + 1) * (1 - A)) * (A + 1)⁻¹ := by rw [hc]
    _ = (1 - A) * (A + 1)⁻¹ := by rw [← Matrix.mul_assoc (A + 1)⁻¹, h2, Matrix.one_mul]
