import OMAStatements.S_mo_186445

theorem OMA.solution : type_of% @OMA.S_mo_186445.main := by
  intro J h
  have h0 := h ![1,0,0] (by intro h'; have := congrFun h' 0; simp at this)
  have h1 := h ![0,1,0] (by intro h'; have := congrFun h' 1; simp at this)
  have h2 := h ![0,0,1] (by intro h'; have := congrFun h' 2; simp at this)
  simp [Fin.sum_univ_three] at h0 h1 h2
  simp only [Fin.sum_univ_three]
  linarith
