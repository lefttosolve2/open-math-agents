import OMAStatements.S_mo_360441

theorem OMA.solution : type_of% @OMA.S_mo_360441.main := by
  intro p12 p13 p14 p23 p24 p34
  constructor
  · rintro ⟨rfl, rfl, h⟩
    simp only [zero_mul, sub_zero, zero_add, mul_eq_zero] at h
    rcases h with rfl | rfl
    · exact Or.inl ⟨rfl, rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl, rfl⟩
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> simp
