import OMAStatements.S_mo_227986

theorem OMA.solution : type_of% @OMA.S_mo_227986.main := by
  intro C
  refine ⟨max C 0 + 1, by positivity, ?_⟩
  rw [div_lt_one (by positivity)]
  linarith [le_max_left C 0]
