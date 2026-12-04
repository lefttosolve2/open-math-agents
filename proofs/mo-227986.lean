import OMAStatements.S_mo_227986

theorem OMA.solution : type_of% @OMA.S_mo_227986.main := by
  intro C
  refine ⟨|C| + 1, by positivity, ?_⟩
  apply (div_lt_one (by positivity)).2
  have := le_abs_self C
  linarith