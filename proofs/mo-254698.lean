import OMAStatements.S_mo_254698

theorem OMA.solution : type_of% @OMA.S_mo_254698.main := by
  constructor
  · rintro ⟨x, y, z⟩ h
    simp only [OMA.S_mo_254698.V, Set.mem_ofPred_eq, OMA.S_mo_254698.g1,
      OMA.S_mo_254698.g2] at h ⊢
    constructor
    · linear_combination h
    · linear_combination h
  · rintro ⟨x, y, z⟩
    simp [OMA.S_mo_254698.g1]
