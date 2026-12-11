import OMAStatements.S_mse_75246
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_75246.main := by
  intro X Y Z f g hf hg
  exact hg.comp hf
