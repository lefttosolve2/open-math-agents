import OMAStatements.S_mse_253518

open OMA.S_mse_253518

theorem OMA.solution : type_of% @OMA.S_mse_253518.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext ⟨x, y⟩
    simp only [Set.mem_union, lower, upper, square, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) <;>
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3, h4⟩
      by_cases h : x + y ≤ 1
      · exact Or.inl ⟨h1, h3, h⟩
      · exact Or.inr ⟨h2, h4, by linarith⟩
  · ext ⟨x, y⟩
    simp only [Set.mem_image, upper, lower, halfTurn, Set.mem_ofPred_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨(1 - x, 1 - y), ⟨by linarith, by linarith, by linarith⟩, by ring, by ring⟩
    · rintro ⟨⟨a, b⟩, ⟨h1, h2, h3⟩, rfl, rfl⟩
      exact ⟨by linarith, by linarith, by linarith⟩
  · intro ⟨x, y⟩
    simp only [diamond, Set.mem_ofPred_eq, Set.mem_image, lower]
    constructor
    · intro h
      by_cases hx : 0 ≤ x
      · by_cases hy : 0 ≤ y
        · refine ⟨0, (x, y), ⟨hx, hy, ?_⟩, rfl⟩
          rw [abs_of_nonneg hx, abs_of_nonneg hy] at h; linarith
        · refine ⟨3, (-y, x), ⟨by linarith, hx, ?_⟩, ?_⟩
          · rw [abs_of_nonneg hx, abs_of_neg (not_le.mp hy)] at h; linarith
          · simp [rotate]
      · by_cases hy : 0 ≤ y
        · refine ⟨1, (y, -x), ⟨hy, by linarith, ?_⟩, ?_⟩
          · rw [abs_of_neg (not_le.mp hx), abs_of_nonneg hy] at h; linarith
          · simp [rotate]
        · refine ⟨2, (-x, -y), ⟨by linarith, by linarith, ?_⟩, ?_⟩
          · rw [abs_of_neg (not_le.mp hx), abs_of_neg (not_le.mp hy)] at h; linarith
          · simp [rotate]
    · rintro ⟨i, ⟨a, b⟩, ⟨ha, hb, hab⟩, hi⟩
      fin_cases i <;> simp [rotate] at hi <;> rcases hi with ⟨rfl, rfl⟩ <;>
        simp only [abs_neg, abs_of_nonneg ha, abs_of_nonneg hb] <;> linarith
  · intro ⟨x, y⟩ i j hx hy hi hj
    rcases hi with ⟨⟨a, b⟩, ⟨ha, hb, _⟩, hi⟩
    rcases hj with ⟨⟨c, d⟩, ⟨hc, hd, _⟩, hj⟩
    fin_cases i <;> fin_cases j <;> simp [rotate] at hi hj ⊢ <;>
      rcases hi with ⟨rfl, rfl⟩ <;> rcases hj with ⟨h1, h2⟩ <;> exfalso <;>
      first | exact hx (by linarith) | exact hy (by linarith)
