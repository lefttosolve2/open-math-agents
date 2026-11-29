import OMAStatements.S_oeis_a338124

-- Credit: @max-otc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_oeis_a338124.main := by
  intro n hn
  have h : ¬ n ≤ 46 := by omega
  rw [OMA.S_oeis_a338124.a.eq_def]
  simp only [h, if_false]
