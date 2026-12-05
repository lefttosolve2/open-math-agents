import OMAStatements.S_mo_415474

-- Problem: mo-415474
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_415474.main := by
  intro K U V W _ _ _ _ _ _ _ _ _ _ f g hf hg hd
  have h1 := LinearMap.finrank_le_finrank_of_injective hf
  have h2 : Module.finrank K W ≤ Module.finrank K U := by
    have h3 := LinearMap.finrank_range_add_finrank_ker g
    rw [LinearMap.range_eq_top.2 hg, finrank_top] at h3
    omega
  have hUV : Module.finrank K U = Module.finrank K V := by omega
  have hUW : Module.finrank K U = Module.finrank K W := by omega
  exact ⟨⟨hf, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hUV).1 hf⟩, ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hUW).2 hg, hg⟩⟩
