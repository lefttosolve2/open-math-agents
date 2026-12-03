import OMAStatements.S_mse_1784284
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1784284.main := by
  exact csSup_Ico (by norm_num)
