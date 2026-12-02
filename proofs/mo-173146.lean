import OMAStatements.S_mo_173146

theorem OMA.solution : type_of% @OMA.S_mo_173146.main := by
  intro _ _ _ _ _ _ _ hf hbij
  exact isHomeomorph_iff_continuous_bijective.mpr ⟨hf, hbij⟩
