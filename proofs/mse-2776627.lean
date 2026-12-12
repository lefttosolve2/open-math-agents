import OMAStatements.S_mse_2776627
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2776627.main := by
  intro n A P d hP hd hA
  have hdd : Matrix.diagonal d * Matrix.diagonal d = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    rcases hd i with h | h <;> rw [h] <;> norm_num
  have hAA : A * A = 1 := by
    rw [hA]
    calc P * Matrix.diagonal d * P⁻¹ * (P * Matrix.diagonal d * P⁻¹)
        = P * Matrix.diagonal d * (P⁻¹ * P) * Matrix.diagonal d * P⁻¹ := by
          simp only [mul_assoc]
      _ = P * (Matrix.diagonal d * Matrix.diagonal d) * P⁻¹ := by
          rw [Matrix.nonsing_inv_mul P hP, mul_one]
          simp only [mul_assoc]
      _ = 1 := by rw [hdd, mul_one, Matrix.mul_nonsing_inv P hP]
  exact Matrix.inv_eq_left_inv hAA
