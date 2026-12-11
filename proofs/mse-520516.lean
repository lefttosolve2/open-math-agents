import OMAStatements.S_mse_520516
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_520516.main := by
  exact csSup_Icc (by norm_num)
