import OMAStatements.S_mo_217567

theorem OMA.solution : type_of% @OMA.S_mo_217567.main := by
  intro x h0 h1
  have hx0 : x ≠ 0 := h0.ne'
  have hx1 : 1 - x ≠ 0 := sub_ne_zero.mpr h1.ne'
  refine ⟨?_, ?_⟩
  · simp only [OMA.S_mo_217567.g, sub_sub_cancel]
    field_simp
    ring
  · dsimp [OMA.S_mo_217567.g]
    field_simp
    ring
