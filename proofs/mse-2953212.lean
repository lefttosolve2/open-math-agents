import OMAStatements.S_mse_2953212
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2953212.main := by
  intro α A B h h2
  exact Finset.eq_of_subset_of_card_le h (le_of_eq h2.symm)
