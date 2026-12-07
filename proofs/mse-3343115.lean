import OMAStatements.S_mse_3343115
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3343115.main := by
  intro m P A hP n
  have hdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  have e : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hdet
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, Matrix.mul_one, Matrix.nonsing_inv_mul P hdet]
  | succ n ih =>
    rw [pow_succ (P⁻¹ * A * P) n, ih, pow_succ A n]
    calc P⁻¹ * A ^ n * P * (P⁻¹ * A * P) = P⁻¹ * A ^ n * (P * P⁻¹) * A * P := by
          simp only [Matrix.mul_assoc]
      _ = P⁻¹ * (A ^ n * A) * P := by
          rw [e, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
