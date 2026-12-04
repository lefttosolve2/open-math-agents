import OMAStatements.S_mo_426988

theorem OMA.solution : type_of% @OMA.S_mo_426988.main := by
  intro n φ rows hpi hcov a
  constructor
  · rintro ⟨row, hrow, ha⟩
    exact (hpi row hrow).2.1 a ha
  · rintro ⟨col, hcol, ha⟩
    obtain ⟨row, hrow, hsub⟩ := hcov col hcol
    exact ⟨row, hrow, fun lit hlit => ha lit (hsub hlit)⟩
