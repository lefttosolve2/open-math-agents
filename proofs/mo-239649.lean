import OMAStatements.S_mo_239649

theorem OMA.solution : type_of% @OMA.S_mo_239649.main := fun f g z hg => by
  have : Complex.normSq g ≠ 0 := by simpa
  simp [div_sub' hg, Complex.normSq_div]
  field_simp
  ring
