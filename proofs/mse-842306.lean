import OMAStatements.S_mse_842306
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_842306.main := by
  intro α _ A B
  have := Finset.card_sdiff_add_card_inter A B
  omega
