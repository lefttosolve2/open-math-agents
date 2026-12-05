import OMAStatements.S_mo_360441

theorem OMA.solution : type_of% @OMA.S_mo_360441.main := by
  intro p12 p13 p14 p23 p24 p34
  constructor
  · rintro ⟨h12,h13,h⟩
    simp only [h12,h13,zero_mul,zero_sub,neg_zero,zero_add] at h
    rcases mul_eq_zero.mp h with h14 | h23
    · exact Or.inl ⟨h12,h13,h14⟩
    · exact Or.inr ⟨h12,h13,h23⟩
  · rintro (⟨h12,h13,h14⟩ | ⟨h12,h13,h23⟩)
    · simp [h12,h13,h14]
    · simp [h12,h13,h23]