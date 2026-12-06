import OMAStatements.S_oeis_a338124

open OMA.S_oeis_a338124

theorem OMA.solution : type_of% @OMA.S_oeis_a338124.main := by
  intro n hn
  conv_lhs => rw [a.eq_def]
  exact if_neg (by omega)