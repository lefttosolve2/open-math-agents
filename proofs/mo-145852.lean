import OMAStatements.S_mo_145852

theorem OMA.solution : type_of% @OMA.S_mo_145852.main := by
  intro n x hx
  refine ⟨fun i => ?_, ⟨fun h i => ?_, fun h i => ?_⟩⟩
  · rw [sub_add_cancel, one_div, inv_inv]
  · have h1 := h i
    have hxi := hx i
    rw [sub_nonneg, le_div_iff₀ hxi] at h1
    linarith
  · have hxi := hx i
    rw [sub_nonneg, le_div_iff₀ hxi]
    linarith [h i]
