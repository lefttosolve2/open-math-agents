import OMAStatements.S_mse_1753226
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1753226.main := by
  intro A B _ _ h f hf
  exact absurd (Fintype.card_le_of_injective f hf) (not_le.mpr h)
