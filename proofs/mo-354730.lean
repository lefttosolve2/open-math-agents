import OMAStatements.S_mo_354730

-- Problem: mo-354730
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_354730.main := by
  refine ⟨by simp, fun s t => by rw [neg_add, Real.exp_add], fun t => ?_, fun t ht => ⟨Real.exp_pos _, ?_⟩⟩
  · have h := (hasDerivAt_neg' t).exp
    simpa using h
  · have h := Real.exp_lt_exp.2 (show -t < 0 by linarith)
    simpa using h
