import OMAStatements.S_mse_1781717
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1781717.main := by
  intro K _ n A B P d e hP hA hB
  have h1 : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hP
  have h2 : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hP
  have eA : A = P * Matrix.diagonal d * P⁻¹ := by
    rw [← hA]
    simp only [Matrix.mul_assoc, h1, Matrix.mul_one]
    rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  have eB : B = P * Matrix.diagonal e * P⁻¹ := by
    rw [← hB]
    simp only [Matrix.mul_assoc, h1, Matrix.mul_one]
    rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  rw [eA, eB]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc P⁻¹ P, h2, Matrix.one_mul, ← Matrix.mul_assoc P⁻¹ P, h2, Matrix.one_mul]
  rw [← Matrix.mul_assoc (Matrix.diagonal d), ← Matrix.mul_assoc (Matrix.diagonal e),
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  have hde : (fun i => d i * e i) = fun i => e i * d i := funext fun i => mul_comm _ _
  rw [hde]
