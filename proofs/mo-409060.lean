import OMAStatements.S_mo_409060

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_409060.main := by
  refine ⟨⟨grpTypeEquivalenceGrp, ?_⟩⟩
  exact Iso.refl _
