import OMAStatements.S_mo_448968

theorem OMA.solution : type_of% @OMA.S_mo_448968.main := by
  intro K E L _ _ _ _ _ _ _ _ ⟨e₀⟩ x
  constructor
  · rintro ⟨y, hy⟩
    have hfix : ∀ σ : E ≃ₐ[K] E, σ x = x := by
      intro σ
      have h1 : e₀ x = y := hy e₀
      have h2 : (σ.trans e₀) x = y := hy (σ.trans e₀)
      rw [AlgEquiv.trans_apply] at h2
      exact e₀.injective (h2.trans h1.symm)
    have hmem : x ∈ IntermediateField.fixedField (⊤ : Subgroup (E ≃ₐ[K] E)) := by
      intro ⟨σ, _⟩
      exact hfix σ
    rw [IsGalois.fixedField_top] at hmem
    exact IntermediateField.mem_bot.mp hmem
  · rintro ⟨c, rfl⟩
    refine ⟨algebraMap K L c, fun e => ?_⟩
    exact e.commutes c
