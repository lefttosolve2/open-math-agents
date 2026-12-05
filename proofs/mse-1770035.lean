import OMAStatements.S_mse_1770035
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1770035.main := by
  intro a b
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg b])
