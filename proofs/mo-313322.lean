import OMAStatements.S_mo_313322

theorem OMA.solution : type_of% @OMA.S_mo_313322.main := fun f hf D hD => by
  rw [← closure_image_closure hf, hD.closure_eq, Set.image_univ]
