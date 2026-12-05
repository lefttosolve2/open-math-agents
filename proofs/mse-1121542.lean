import OMAStatements.S_mse_1121542
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1121542.main := by
  intro P h
  exact not_not.mp h
