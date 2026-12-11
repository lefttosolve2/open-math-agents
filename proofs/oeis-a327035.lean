import OMAStatements.S_oeis_a327035

open OMA.S_oeis_a327035


theorem OMA.solution : type_of% @OMA.S_oeis_a327035.main := by
  intro n
  exact Nat.zero_le _
