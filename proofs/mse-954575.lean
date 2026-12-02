import OMAStatements.S_mse_954575
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_954575.main := by
  intro G _ _ p _ h
  exact IsPGroup.iff_card.1 h
