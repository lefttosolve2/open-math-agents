import OMAStatements.S_mo_354786
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_354786.main := by
  exact Set.infinite_of_not_bddAbove Nat.not_bddAbove_setOfPred_prime
