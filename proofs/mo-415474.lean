import OMAStatements.S_mo_415474

namespace OMA.P_mo_415474

theorem solution : type_of% @OMA.S_mo_415474.main := by
  intro K U V W _ _ _ _ _ _ _ _ _ _ f g hf hg hd
  have h1 : Module.finrank K U ≤ Module.finrank K V :=
    LinearMap.finrank_le_finrank_of_injective hf
  have h2 : Module.finrank K W ≤ Module.finrank K U :=
    LinearMap.finrank_le_finrank_of_surjective hg
  have hUV : Module.finrank K U = Module.finrank K V := by omega
  have hUW : Module.finrank K U = Module.finrank K W := by omega
  exact ⟨⟨hf, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hUV).mp hf⟩,
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hUW).mpr hg, hg⟩⟩

end OMA.P_mo_415474

theorem OMA.solution : type_of% @OMA.S_mo_415474.main :=
  OMA.P_mo_415474.solution
