import OMAStatements.S_mse_3287448
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3287448.main := by
  exact isOpen_ne_fun Real.continuous_sin continuous_id
