import OMAStatements.S_mse_35368
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_35368.main := by
  intro p q hp hq
  exact hq.2 hp
