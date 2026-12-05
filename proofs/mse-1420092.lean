import OMAStatements.S_mse_1420092
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1420092.main := by
  intro α β s t
  exact Finset.card_product s t
