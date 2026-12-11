import OMAStatements.S_mse_1540498
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1540498.main := by
  intro S _ h
  have h2 : (2 : S) ^ 3 - 2 = 0 := h 2
  calc (6 : S) = 2 ^ 3 - 2 := by norm_num
    _ = 0 := h2
