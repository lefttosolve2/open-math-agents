import OMAStatements.S_mse_2630499
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2630499.main := by
  intro n A B C hA hC h
  have h1 : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hA
  have h2 : C * C⁻¹ = 1 := Matrix.mul_nonsing_inv C hC
  calc B = (A⁻¹ * A) * B * (C * C⁻¹) := by rw [h1, h2]; simp
    _ = A⁻¹ * (A * B * C) * C⁻¹ := by simp only [Matrix.mul_assoc]
    _ = A⁻¹ * C⁻¹ := by rw [h]; simp
