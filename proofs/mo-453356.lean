import OMAStatements.S_mo_453356

theorem OMA.solution : type_of% @OMA.S_mo_453356.main := by
  intro a b h
  by_cases ha : a = 0
  · have hb : b ≠ 0 := h.resolve_left (not_not.mpr ha)
    exact ⟨-b⁻¹, 0, by rw [ha]; field_simp; ring⟩
  · exact ⟨0, a⁻¹, by field_simp; ring⟩
