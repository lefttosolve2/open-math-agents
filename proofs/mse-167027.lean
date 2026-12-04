import OMAStatements.S_mse_167027
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_167027.main := by
  intro a b c x y z
  nlinarith [sq_nonneg (a * y - b * x), sq_nonneg (b * z - c * y), sq_nonneg (a * z - c * x)]
