import OMAStatements.S_mo_484179

theorem OMA.solution : type_of% @OMA.S_mo_484179.main := fun X tX =>
  ⟨.vietoris X, rfl, fun Y tY f hf => hf.image_vietoris, fun u hu K hK => by subst hu; exact hK.nhds_hausdorff_eq_nhds_vietoris⟩
