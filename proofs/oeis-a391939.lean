import OMAStatements.S_oeis_a391939

open OMA.S_oeis_a391939

theorem OMA.solution : type_of% @OMA.S_oeis_a391939.main := by
  intro he n hn
  have hne : derivative n ≠ primorialExp n := fun h => hn (he n h)
  unfold inA391939 inA351228
  exact and_congr_right fun _ => by omega
