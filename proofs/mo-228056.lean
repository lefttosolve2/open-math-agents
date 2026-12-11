import OMAStatements.S_mo_228056

theorem OMA.solution : type_of% @OMA.S_mo_228056.main := fun I a b c =>
  ⟨by rintro ⟨x, rfl | rfl, h⟩ <;> simp_all, by rintro (h | h); exacts [⟨0, by simp [h]⟩, ⟨1, by simp [h]⟩]⟩
