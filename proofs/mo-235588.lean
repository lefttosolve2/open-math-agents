import OMAStatements.S_mo_235588
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_235588.main := by
  intro n F
  exact Finset.card_le_card_shatterer F
