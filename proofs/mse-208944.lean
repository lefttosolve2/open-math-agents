import OMAStatements.S_mse_208944
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_208944.main := by
  intro a h n
  have h2 : 1 - a ≠ 0 := sub_ne_zero.2 (Ne.symm h)
  rw [geom_sum_eq h, div_eq_div_iff (sub_ne_zero.2 h) h2]
  ring
