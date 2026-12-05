import OMAStatements.S_mo_173520

-- Problem: mo-173520
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_173520.main := by
  intro a b hab ha hb
  have hF := frobeniusNumber_pair hab ha hb
  have hmem : ∀ k : ℕ, k ∈ AddSubmonoid.closure ({a, b} : Set ℕ) ↔
      ∃ i j : ℕ, k = i * a + j * b := by
    intro k
    rw [AddSubmonoid.mem_closure_pair]
    constructor
    · rintro ⟨i, j, h⟩
      exact ⟨i, j, by simpa [smul_eq_mul] using h.symm⟩
    · rintro ⟨i, j, h⟩
      exact ⟨i, j, by simpa [smul_eq_mul] using h.symm⟩
  constructor
  · rw [← hmem]
    exact hF.1
  · intro k hk
    rw [← hmem]
    by_contra hcon
    exact absurd (hF.2 hcon) (not_le.2 hk)
