import OMAStatements.S_mse_1096654
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1096654.main := by
  intro n A B h
  have h0 : A * (A * (B * B)) = 1 := by
    rw [← mul_assoc]
    exact h
  have hA : IsUnit A.det := Matrix.isUnit_det_of_right_inverse h0
  have h1 : A⁻¹ = A * (B * B) := Matrix.inv_eq_right_inv h0
  have h3 : A * (B * B) * A = 1 := by
    rw [← h1, Matrix.nonsing_inv_mul A hA]
  have h2 : A * B * (B * A) = 1 := by
    rw [← h3]
    simp only [mul_assoc]
  rw [← Matrix.mul_inv_rev]
  exact Matrix.inv_eq_right_inv h2
