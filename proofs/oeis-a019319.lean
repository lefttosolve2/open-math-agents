import OMAStatements.S_oeis_a019319

-- Credit: @max-otc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_oeis_a019319.main := by
  refine ⟨12, fun n hn => ?_⟩
  unfold OMA.S_oeis_a019319.a
  rw [if_neg (by omega), if_neg (by omega)]
