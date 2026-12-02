import OMAStatements.S_mse_2202953
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2202953.main := by
  refine ⟨3 * 2017 ^ 504, 44 * 2017 ^ 1008, ?_⟩
  set_option exponentiation.threshold 5000 in norm_num
