import OMAStatements.S_mo_370366

theorem OMA.solution : type_of% @OMA.S_mo_370366.main := fun K V _ _ _ f g =>
  ⟨fun ⟨h1, h2⟩ => ⟨.ofLinearMap f g (LinearMap.ext h2) (LinearMap.ext h1), .refl K V, fun _ => rfl, h2⟩,
    fun ⟨e0, e1, h1, h2⟩ => ⟨fun x => e0.injective (by rw [h2, h1]), fun x => e1.injective (by rw [h1, h2])⟩⟩
