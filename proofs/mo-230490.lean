import OMAStatements.S_mo_230490

theorem OMA.solution : type_of% @OMA.S_mo_230490.main := by
  intro K _ a x y ha
  constructor
  · intro h
    have hx : x ≠ 0 := by
      intro hx0
      rw [hx0, zero_mul] at h
      exact ha h.symm
    refine ⟨hx, (eq_div_iff hx).mpr ?_⟩
    rw [mul_comm]
    exact h
  · rintro ⟨hx, rfl⟩
    rw [mul_div_cancel₀ _ hx]
