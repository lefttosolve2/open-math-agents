import OMAStatements.S_mse_240085
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_240085.main := by
  intro K _ n A h
  have e : A * (A + 1) = 1 := by
    rw [mul_add, mul_one, ← sq, add_comm]
    exact h
  have hd : A.det * (A + 1).det = 1 := by rw [← Matrix.det_mul, e, Matrix.det_one]
  exact (Matrix.isUnit_iff_isUnit_det A).mpr (IsUnit.of_mul_eq_one _ hd)
