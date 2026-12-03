import OMAStatements.S_mo_217754
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_217754.main := by
  intro n F
  have h := F.card_le_card_shatterer.trans F.card_shatterer_le_sum_vcDim
  simpa using h
