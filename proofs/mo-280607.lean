import OMAStatements.S_mo_280607

theorem OMA.solution : type_of% @OMA.S_mo_280607.main := by
  intro n h
  have he := congrArg (Polynomial.eval (-1 : ℚ)) h
  norm_num at he
  have hn : 0 ≤ (0 : ℚ) ^ n := by positivity
  linarith
