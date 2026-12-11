import OMAStatements.S_mo_381019

theorem OMA.solution : type_of% @OMA.S_mo_381019.main := fun h => by
  obtain ⟨s, hs, c, _, he⟩ := h !![-1, 0; 0, 1] (by simp [Matrix.det_fin_two])
  have := congrArg Matrix.det he
  simp [Matrix.det_smul, hs, Matrix.det_fin_two] at this
  nlinarith [sq_nonneg c]
