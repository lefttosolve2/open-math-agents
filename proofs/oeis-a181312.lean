import OMAStatements.S_oeis_a181312

open OMA.S_oeis_a181312

theorem OMA.solution : type_of% @OMA.S_oeis_a181312.main := by
  intro k hk
  exact lt_or_ge (Real.log k) (gpf k : ℝ)
