import OMAStatements.S_mo_168204

open OMA.S_mo_168204

theorem OMA.solution : type_of% @OMA.S_mo_168204.main :=
  Set.infinite_of_not_bddAbove Nat.not_bddAbove_setOfPred_prime
