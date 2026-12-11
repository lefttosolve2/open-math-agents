import OMAStatements.S_mo_284765

theorem OMA.solution : type_of% @OMA.S_mo_284765.main := fun a b R n ha hb => by
  rw [two_mul]; exact (norm_add_le _ _).trans (by simp only [norm_pow]; gcongr)
