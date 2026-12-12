import OMAStatements.S_mo_230490

theorem OMA.solution : type_of% @OMA.S_mo_230490.main := by
  intro K _ a x y ha
  constructor
  · intro h
    have hx : x ≠ 0 := by
      rintro rfl
      exact ha (by simpa using h.symm)
    exact ⟨hx, by field_simp; rw [← h]; ring⟩
  · rintro ⟨hx, rfl⟩
    field_simp
