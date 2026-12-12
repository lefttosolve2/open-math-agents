import OMAStatements.S_mse_4036501
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4036501.main := by
  intro n P hP
  apply Matrix.inv_eq_right_inv
  rw [add_mul, one_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, hP]
  rw [show P - (1 / 2 : ℝ) • P = (1 / 2 : ℝ) • P by
    rw [sub_eq_iff_eq_add, ← add_smul]
    norm_num]
  exact sub_add_cancel _ _
