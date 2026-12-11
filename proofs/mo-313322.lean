import OMAStatements.S_mo_313322

theorem OMA.solution : type_of% @OMA.S_mo_313322.main := by
  intro X Y _ _ f hf D hD
  apply Set.Subset.antisymm
  · exact closure_mono (Set.image_subset_range f D)
  · apply closure_minimal _ isClosed_closure
    rw [← Set.image_univ, ← hD.closure_eq]
    exact image_closure_subset_closure_image hf
