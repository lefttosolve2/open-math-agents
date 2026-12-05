import OMAStatements.S_mo_304683

theorem OMA.solution : type_of% @OMA.S_mo_304683.main := by
  intro M V W _ _ _ f φ Φ hf hφ hΦ
  refine ⟨φ ∘ f ∘ hΦ.toHomeomorph.symm, hφ.comp (hf.comp hΦ.toHomeomorph.symm.continuous), ?_⟩
  intro x
  have h : (⟨Φ x, ⟨x, rfl⟩⟩ : Set.range Φ) = hΦ.toHomeomorph x := rfl
  simp only [Function.comp_apply, h, Homeomorph.symm_apply_apply]
