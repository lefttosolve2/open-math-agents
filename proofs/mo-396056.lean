import OMAStatements.S_mo_396056

theorem OMA.solution : type_of% @OMA.S_mo_396056.main := by
  intro ε hε
  refine ⟨ε / 2, by linarith, by linarith, ?_⟩
  intro x hx _
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [deriv_abs_neg h]
    norm_num
  · simp at hx
    linarith
  · rw [deriv_abs_pos h]
    norm_num
