import OMAStatements.S_mse_1838171
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1838171.main := by
  first | rfl | decide | norm_num [Finset.sum_Icc_succ_top]
