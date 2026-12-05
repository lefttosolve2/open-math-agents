import OMAStatements.S_mse_3440204
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3440204.main := by
  intro f g hf hg
  exact hf.mul hg
