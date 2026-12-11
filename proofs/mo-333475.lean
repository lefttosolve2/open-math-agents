import OMAStatements.S_mo_333475

theorem OMA.solution : type_of% @OMA.S_mo_333475.main := fun a b h => by
  rcases eq_or_ne b 0 with rfl | hb
  · simp at h
    exact ⟨h, rfl⟩
  · exact (irrational_sqrt_two ⟨-a / b, by push_cast; field_simp; linarith⟩).elim
