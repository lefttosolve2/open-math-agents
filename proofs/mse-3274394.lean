import OMAStatements.S_mse_3274394
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3274394.main := by
  intro a b
  exact le_trans (le_abs_self b) (Real.abs_le_sqrt (by nlinarith [sq_nonneg a]))
