import OMAStatements.S_oeis_a353794
/-- n = 0 is allowed: a353793 0 is the empty product 1, which divides everything. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a353794.main) := by
  intro h
  exact h 0 (by norm_num) (by simp [OMA.S_oeis_a353794.a353793])
