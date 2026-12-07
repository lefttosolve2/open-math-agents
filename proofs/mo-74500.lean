import OMAStatements.S_mo_74500

theorem OMA.solution : type_of% @OMA.S_mo_74500.main := by
  intro A B M₁ M₂ M₃ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ α β
  refine ⟨?_, ?_, ?_⟩
  · intro hex
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      have hmem : α x ∈ LinearMap.ker β := hex ▸ LinearMap.mem_range_self α x
      simpa [LinearMap.mem_ker] using hmem
    · intro hy
      have hmem : y ∈ LinearMap.range α := hex.symm ▸ (LinearMap.mem_ker.mpr hy)
      rcases hmem with ⟨x, rfl⟩
      exact ⟨x, rfl⟩
  · intro hinj x y hxy
    exact hinj hxy
  · intro hsurj z
    exact hsurj z
