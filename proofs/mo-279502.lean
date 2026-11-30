import OMAStatements.S_mo_279502

theorem OMA.solution : type_of% @OMA.S_mo_279502.main := by
  intro a c d ha hcd h
  have hpos := h 1
  have hneg := h (-1)
  have heq : (c * 1 + d) / (c + d) = (c * (-1) + d) / (c + d) := by
    rw [hpos, hneg]
    field_simp [ne_of_gt ha]
    <;> ring
  have hnum := (div_left_inj' hcd).mp heq
  linarith
