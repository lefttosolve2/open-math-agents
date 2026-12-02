import OMAStatements.S_mse_1612808
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1612808.main := by
  intro p _ G X _ _ _ hG
  exact hG.card_modEq_card_fixedPoints X
