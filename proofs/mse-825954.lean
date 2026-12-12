import OMAStatements.S_mse_825954
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_825954.main := by
  intro z1 z2
  have h := abs_norm_sub_norm_le z1 (-z2)
  simpa [sub_neg_eq_add] using h
