import OMAStatements.S_mse_2401152
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2401152.main := by
  intro α β f A B h
  exact Set.image_mono h
