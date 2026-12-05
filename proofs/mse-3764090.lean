import OMAStatements.S_mse_3764090
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3764090.main := by
  first | rfl | decide +kernel | norm_num [Finset.sum_Icc_succ_top, Nat.choose]
