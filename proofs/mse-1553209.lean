import OMAStatements.S_mse_1553209
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1553209.main := by
  intro n _ _ R _ A B P hP h hA
  rw [Matrix.isUnit_iff_isUnit_det] at hP hA ⊢
  have hd : P.det * B.det = A.det * P.det := by rw [← Matrix.det_mul, ← Matrix.det_mul, h]
  have hu : IsUnit (P.det * B.det) := by
    rw [hd, mul_comm]
    exact hP.mul hA
  exact isUnit_of_mul_isUnit_right hu
