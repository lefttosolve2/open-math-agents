import OMAStatements.S_mse_3918165
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3918165.main := by
  intro a b c h1 h2
  exact abs_le_max_abs_abs h1 h2
