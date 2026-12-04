import OMAStatements.S_mo_68354

theorem OMA.solution : type_of% @OMA.S_mo_68354.main := by
  intro c₁₁ c₁₂ c₂₂
  constructor
  · rintro ⟨a, b, ha, hb, rfl, rfl, rfl⟩
    exact ⟨sq_nonneg a, mul_nonneg ha hb, sq_nonneg b, by ring⟩
  · rintro ⟨h1, h12, h2, heq⟩
    refine ⟨Real.sqrt c₁₁, Real.sqrt c₂₂, Real.sqrt_nonneg _, Real.sqrt_nonneg _,
      Real.sq_sqrt h1, ?_, Real.sq_sqrt h2⟩
    rw [← Real.sqrt_mul h1, ← heq, Real.sqrt_sq h12]
