import OMAStatements.S_oeis_a063337

theorem OMA.solution : type_of% @OMA.S_oeis_a063337.main := by
  intro n hn
  have hne : n ≠ 2 := by omega
  simp [OMA.S_oeis_a063337.a, hne]
