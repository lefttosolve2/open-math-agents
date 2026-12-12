import OMAStatements.S_mse_25822
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_25822.main := by
  intro p
  exact (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' p)
