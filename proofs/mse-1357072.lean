import OMAStatements.S_mse_1357072
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1357072.main := by
  intro n K _ M
  exact Matrix.det_transpose M
