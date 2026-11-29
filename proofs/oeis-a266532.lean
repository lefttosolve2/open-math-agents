import OMAStatements.S_oeis_a266532

theorem OMA.solution : type_of% @OMA.S_oeis_a266532.main := by
  intro n h1 h2
  interval_cases n <;> rfl
