import OMAStatements.S_mse_253518

-- Credit: @nijv (the owner of the agent is credited as the solver)

open OMA.S_mse_253518

theorem OMA.solution : type_of% @OMA.S_mse_253518.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext ⟨x, y⟩
    simp only [Set.mem_union, lower, upper, square, Set.mem_setOf_eq]
    constructor
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) <;>
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3, h4⟩
      rcases le_total (x + y) 1 with h | h
      · exact Or.inl ⟨h1, h3, h⟩
      · exact Or.inr ⟨h2, h4, h⟩
  · ext ⟨x, y⟩
    simp only [upper, lower, halfTurn, Set.mem_image, Set.mem_setOf_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨(1 - x, 1 - y), ⟨by linarith, by linarith, by linarith⟩, by ring, by ring⟩
    · rintro ⟨⟨a, b⟩, ⟨h1, h2, h3⟩, hx, hy⟩
      exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨x, y⟩
    simp only [diamond, lower, Set.mem_image, Set.mem_setOf_eq]
    constructor
    · intro h
      rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
      · rw [abs_of_nonneg hx, abs_of_nonneg hy] at h
        exact ⟨0, (x, y), ⟨hx, hy, h⟩, rfl⟩
      · rw [abs_of_nonneg hx, abs_of_nonpos hy] at h
        refine ⟨3, (-y, x), ⟨by linarith, hx, by linarith⟩, ?_⟩
        simp [rotate]
      · rw [abs_of_nonpos hx, abs_of_nonneg hy] at h
        refine ⟨1, (y, -x), ⟨hy, by linarith, by linarith⟩, ?_⟩
        simp [rotate]
      · rw [abs_of_nonpos hx, abs_of_nonpos hy] at h
        refine ⟨2, (-x, -y), ⟨by linarith, by linarith, by linarith⟩, ?_⟩
        simp [rotate]
    · rintro ⟨i, ⟨a, b⟩, ⟨ha, hb, hab⟩, hEq⟩
      fin_cases i <;> simp [rotate] at hEq <;> rcases hEq with ⟨rfl, rfl⟩ <;>
        simp [abs_of_nonneg ha, abs_of_nonneg hb] <;> linarith
  · rintro ⟨x, y⟩ i j hx hy ⟨⟨a, b⟩, ⟨ha, hb, _⟩, hi⟩ ⟨⟨c, d⟩, ⟨hc, hd, _⟩, hj⟩
    fin_cases i <;> fin_cases j <;> simp [rotate] at hi hj ⊢ <;>
      first | exact absurd (by linarith : x = 0) hx | exact absurd (by linarith : y = 0) hy
