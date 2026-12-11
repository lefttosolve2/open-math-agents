import OMAStatements.S_mo_422806

theorem OMA.solution : type_of% @OMA.S_mo_422806.main := fun W A _ belief hm s _ _ p =>
  ⟨OrderHom.lfp ⟨fun q => OMA.S_mo_422806.thresholdBelief belief s (p ∩ q), fun q q' h w ⟨S, hS, hw⟩ => ⟨S, hS, fun a ha => hm a (Set.inter_subset_inter_right _ h) (hw a ha)⟩⟩, (OrderHom.map_lfp _).symm⟩
