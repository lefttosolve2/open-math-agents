import OMAStatements.S_mse_4795037
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4795037.main := by
  have h := Real.exp_one_lt_d9
  exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr (by linarith)
