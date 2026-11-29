import OMAStatements.S_mo_53109

-- Credit: @nijv (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_53109.main := by
  intro t
  refine ⟨by ring, ?_⟩
  have hden : t ^ 2 + t / 3 + 1 / 9 ≠ 0 := by
    nlinarith [sq_nonneg (t + 1 / 6)]
  rw [eq_div_iff (pow_ne_zero 3 hden)]
  ring
