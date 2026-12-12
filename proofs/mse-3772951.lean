import OMAStatements.S_mse_3772951
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3772951.main := by
  intro n A B C hA h
  have h1 : (A - B) * (1 + C * A) = A := by
    rw [mul_add, mul_one, ← mul_assoc, h, mul_assoc, Matrix.nonsing_inv_mul A hA, mul_one]
    abel
  have h2 : (A⁻¹ * (A - B)) * (1 + C * A) = 1 := by
    rw [mul_assoc, h1, Matrix.nonsing_inv_mul A hA]
  have h3 : (1 + C * A) * (A⁻¹ * (A - B)) = 1 := mul_eq_one_comm.mp h2
  have h4 : (1 + C * A) * (A⁻¹ * (A - B)) = A⁻¹ * (A - B) + C * (A - B) := by
    rw [add_mul, one_mul, mul_assoc C A, ← mul_assoc A, Matrix.mul_nonsing_inv A hA, one_mul]
  have h5 : A⁻¹ * (A - B) = 1 - A⁻¹ * B := by
    rw [mul_sub, Matrix.nonsing_inv_mul A hA]
  rw [h3, h5] at h4
  calc C * (A - B) = (1 - A⁻¹ * B + C * (A - B)) - 1 + A⁻¹ * B := by abel
    _ = 1 - 1 + A⁻¹ * B := by rw [← h4]
    _ = A⁻¹ * B := by abel
