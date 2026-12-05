import OMAStatements.S_mse_2533915
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2533915.main := by
  simpa using tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 3)
