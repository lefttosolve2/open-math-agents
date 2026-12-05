import OMAStatements.S_mo_186445

-- Problem: mo-186445
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_186445.main := by
  intro J h
  have h0 := h ![1, 0, 0] (by
    intro hv
    have := congrFun hv 0
    simp at this)
  have h1 := h ![0, 1, 0] (by
    intro hv
    have := congrFun hv 1
    simp at this)
  have h2 := h ![0, 0, 1] (by
    intro hv
    have := congrFun hv 2
    simp at this)
  simp [Fin.sum_univ_three] at h0 h1 h2
  rw [Fin.sum_univ_three]
  linarith
