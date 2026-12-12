import OMAStatements.S_mse_330891
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_330891.main := by
  intro m n A x y
  rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
