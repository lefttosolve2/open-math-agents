import OMAStatements.S_mo_230490

theorem OMA.solution : type_of% @OMA.S_mo_230490.main := by
  intro K _ a x y ha
  constructor
  · intro h
    have hx : x ≠ 0 := by
      intro hx0
      rw [hx0, zero_mul] at h
      exact ha h.symm
    exact ⟨hx, by rw [← h, mul_div_cancel_left₀ y hx]⟩
  · rintro ⟨hx, rfl⟩
    exact mul_div_cancel₀ a hx
