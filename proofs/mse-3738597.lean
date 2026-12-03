import OMAStatements.S_mse_3738597
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3738597.main := by
  exact (Real.lt_sqrt (by positivity)).mpr (by norm_num)
