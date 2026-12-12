import OMAStatements.S_mo_230490

theorem OMA.solution : type_of% @OMA.S_mo_230490.main := by
  intro K _ a x y ha
  constructor
  · intro h
    have hx : x ≠ 0 := by
      intro hx
      subst x
      simp at h
      exact ha h.symm
    constructor
    · exact hx
    · field_simp [hx]
      simpa [mul_comm] using h
  · rintro ⟨hx, hy⟩
    rw [hy]
    field_simp [hx]
