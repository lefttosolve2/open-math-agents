import OMAStatements.S_mo_426988

theorem OMA.solution : type_of% @OMA.S_mo_426988.main := by
  intro n φ rows hrows hcols assignment
  constructor
  · rintro ⟨row, hrow, hh⟩
    exact (hrows row hrow).2.1 assignment hh
  · rintro ⟨col, hcol, hh⟩
    obtain ⟨row, hrow, hsub⟩ := hcols col hcol
    exact ⟨row, hrow, fun lit hlit => hh lit (hsub hlit)⟩
