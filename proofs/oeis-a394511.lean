import OMAStatements.S_oeis_a394511

open OMA.S_oeis_a394511

theorem OMA.solution : type_of% @OMA.S_oeis_a394511.main := by
  intro n hn
  simp only [a, if_neg (show n ≠ 1 by omega), if_neg (show ¬ n ≤ 5 by omega)]
  omega