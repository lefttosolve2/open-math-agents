import OMAStatements.S_mo_216211

theorem OMA.solution : type_of% @OMA.S_mo_216211.main := by
  intro a₁ a₂ b₁ b₂
  constructor
  · rintro ⟨x₁, x₂, hs, ha₁, hb₁, ha₂, hb₂⟩
    exact le_trans (max_le ha₁ (by linarith)) (le_min hb₁ (by linarith))
  · intro h
    let x := max a₁ (1 - b₂)
    have hx : x ≤ b₁ := h.trans (min_le_left _ _)
    have hy : x ≤ 1 - a₂ := h.trans (min_le_right _ _)
    have hz : 1 - b₂ ≤ x := le_max_right _ _
    exact ⟨x, 1 - x, by ring, le_max_left _ _, hx, by linarith, by linarith⟩
