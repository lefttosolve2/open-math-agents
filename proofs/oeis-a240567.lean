import OMAStatements.S_oeis_a240567

open OMA.S_oeis_a240567

theorem OMA.solution : type_of% @OMA.S_oeis_a240567.main := by
  intro n hn
  rw [a, if_neg (by omega)]
