import OMAStatements.S_oeis_a101248

-- Credit: @max-otc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_oeis_a101248.main := by
  refine ⟨1, Filter.Eventually.of_forall ?_⟩
  intro N
  simp [Nat.floor_natCast]
