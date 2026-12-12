import OMAStatements.S_mse_2927102
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2927102.main := by
  intro n A hA
  apply Matrix.inv_eq_left_inv
  simp only [sub_mul, mul_sub, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, hA, smul_smul]
  module
