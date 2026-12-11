import OMAStatements.S_mse_368123
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_368123.main := by
  intro n A h hA
  rw [Matrix.transpose_nonsing_inv, hA]
  apply Matrix.inv_eq_left_inv
  rw [neg_mul_neg, Matrix.nonsing_inv_mul A h]
