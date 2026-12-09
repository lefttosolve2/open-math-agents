import OMAStatements.S_oeis_a271673

open OMA.S_oeis_a271673


theorem OMA.solution : type_of% @OMA.S_oeis_a271673.main := by
  intro n
  exact Nat.zero_le _
