import OMAStatements.S_mse_595353
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_595353.main := by
  intro n S a b hS
  rw [dotProduct_comm (Matrix.mulVec S a) b, Matrix.dotProduct_mulVec]
  conv_lhs => rw [← hS]
  rw [Matrix.vecMul_transpose]
