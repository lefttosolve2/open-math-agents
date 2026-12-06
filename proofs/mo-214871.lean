import OMAStatements.S_mo_214871

theorem OMA.solution : type_of% @OMA.S_mo_214871.main := by
  refine ⟨?_, ?_⟩
  · intro x₁ x₂ y₁ y₂ hx hy
    have hsum : (x₁ + y₁) ^ 2 + (x₂ + y₂) ^ 2 + ((x₁ - y₁) ^ 2 + (x₂ - y₂) ^ 2) ≤ 4 := by
      nlinarith
    rcases le_or_gt ((x₁ + y₁) ^ 2 + (x₂ + y₂) ^ 2) 2 with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  · intro m hm h
    norm_num at h
    linarith
