import OMAStatements.S_mse_3533440
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3533440.main := by
  intro B G _ knows h
  exact (Finset.all_card_le_biUnion_card_iff_exists_injective knows).1 h
