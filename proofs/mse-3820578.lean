import OMAStatements.S_mse_3820578
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3820578.main := by
  intro n A C hA hC hAC
  have e1 : A⁻¹ + C⁻¹ = A⁻¹ * (A + C) * C⁻¹ := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.nonsing_inv_mul _ hA, Matrix.one_mul, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hC, Matrix.mul_one, add_comm]
  have e2 : (A⁻¹ + C⁻¹)⁻¹ = C * (A + C)⁻¹ * A := by
    rw [e1, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ hC,
      Matrix.nonsing_inv_nonsing_inv _ hA, Matrix.mul_assoc]
  have hAC' : (A + C) * (A + C)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hAC
  rw [e2]
  calc A⁻¹ - (A + C)⁻¹ = A⁻¹ * ((A + C) * (A + C)⁻¹) - A⁻¹ * A * (A + C)⁻¹ := by
        rw [hAC', Matrix.mul_one, Matrix.nonsing_inv_mul _ hA, Matrix.one_mul]
    _ = A⁻¹ * C * (A + C)⁻¹ := by noncomm_ring
    _ = A⁻¹ * (C * (A + C)⁻¹ * A) * A⁻¹ := by
        simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hA, Matrix.mul_one]
