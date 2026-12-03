import OMAStatements.S_mse_1225767
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1225767.main := by
  intro x
  exact (Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)).symm
