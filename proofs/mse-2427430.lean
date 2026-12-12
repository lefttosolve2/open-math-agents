import OMAStatements.S_mse_2427430
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2427430.main := by
  intro k n x
  exact norm_sum_le _ _
