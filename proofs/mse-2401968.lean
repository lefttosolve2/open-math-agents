import OMAStatements.S_mse_2401968
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2401968.main := by
  intro α P Q h z
  exact h.2 z (h.1 z)
