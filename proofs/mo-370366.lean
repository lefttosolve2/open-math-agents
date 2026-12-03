import OMAStatements.S_mo_370366

theorem OMA.solution : type_of% @OMA.S_mo_370366.main := by
  intro K V _ _ _ f g
  constructor
  · rintro ⟨h₀, h₁⟩
    let e : V ≃ₗ[K] V := LinearEquiv.ofLinear f g
      (LinearMap.ext h₁) (LinearMap.ext h₀)
    exact ⟨e, LinearEquiv.refl K V, fun x => rfl, h₁⟩
  · rintro ⟨e₀, e₁, h₀, h₁⟩
    exact ⟨fun x => e₀.injective ((h₁ _).trans (h₀ _)),
      fun x => e₁.injective ((h₀ _).trans (h₁ _))⟩
