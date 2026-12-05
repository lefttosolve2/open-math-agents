import OMAStatements.S_mo_415474

theorem OMA.solution : type_of% @OMA.S_mo_415474.main := by
  intro K U V W _ _ _ _ _ _ _ _ _ _ f g hf hg hd
  have h₁ : Module.finrank K U ≤ Module.finrank K V := LinearMap.finrank_le_finrank_of_injective hf
  have h₂ : Module.finrank K W ≤ Module.finrank K U := LinearMap.finrank_le_finrank_of_surjective hg
  have huv : Module.finrank K U = Module.finrank K V := by omega
  have huw : Module.finrank K U = Module.finrank K W := by omega
  exact ⟨⟨hf, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank huv).mp hf⟩,
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank huw).mpr hg, hg⟩⟩