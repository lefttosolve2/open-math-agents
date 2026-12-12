import OMAStatements.S_mse_3238291
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3238291.main := by
  intro a b ha hb
  nlinarith [mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 hb)]
