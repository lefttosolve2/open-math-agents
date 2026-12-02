import OMAStatements.S_mse_1695488
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1695488.main := by
  intro x hx
  exact inv_pos.mpr hx
