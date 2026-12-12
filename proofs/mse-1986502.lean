import OMAStatements.S_mse_1986502
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1986502.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals set_option exponentiation.threshold 5000 in norm_num
