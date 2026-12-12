import OMAStatements.S_mse_2921333
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2921333.main := by
  intro m n p q _ _ _ _ A B C D hA hB hC hD
  have hS : A * B * C * D = A * A.transpose := by
    rw [hA]
    simp only [Matrix.mul_assoc]
  have h1 : (A * B * C * D).transpose = A * B * C * D := by
    rw [hS, Matrix.transpose_mul, Matrix.transpose_transpose]
  have h3 : (A * B * C * D).transpose = A * B * C * D * (A * B * C * D) * (A * B * C * D) := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul, hD, hC, hB, hA]
    simp only [Matrix.mul_assoc]
  rw [← h3, h1]
