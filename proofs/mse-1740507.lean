import OMAStatements.S_mse_1740507
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1740507.main := by
  intro n A B h
  have h2 : A.det * B.det = 1 := by
    rw [← Matrix.det_mul, h, Matrix.det_one]
  exact Int.isUnit_iff.mp (IsUnit.of_mul_eq_one _ h2)
