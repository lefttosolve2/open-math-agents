import OMAStatements.S_mo_370366

theorem OMA.solution : type_of% @OMA.S_mo_370366.main := by
  intro K V _ _ _ f g
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨LinearEquiv.ofLinear f g (LinearMap.ext h2) (LinearMap.ext h1), LinearEquiv.refl K V,
      fun x => rfl, fun x => h2 x⟩
  · rintro ⟨e₀, e₁, h1, h2⟩
    have hf : ∀ x, f x = e₁.symm (e₀ x) := fun x => by rw [← h1 x, LinearEquiv.symm_apply_apply]
    have hg : ∀ x, g x = e₀.symm (e₁ x) := fun x => by rw [← h2 x, LinearEquiv.symm_apply_apply]
    exact ⟨fun x => by rw [hf, hg, LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply],
      fun x => by rw [hg, hf, LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]⟩
