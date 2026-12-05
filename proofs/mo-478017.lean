import OMAStatements.S_mo_478017

theorem OMA.solution : type_of% @OMA.S_mo_478017.main := by
  intro Ω 𝕜 _ _ _ _ μ _ m n r P D x _ _ _ _ _ _ _
  refine ⟨0, 0, ?_, ?_⟩
  · ext a b
    simp [OMA.S_mo_478017.meanM]
  · ext a b
    simp [OMA.S_mo_478017.meanM]
