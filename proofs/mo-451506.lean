import OMAStatements.S_mo_451506

theorem OMA.solution : type_of% @OMA.S_mo_451506.main := by
  intro v
  exact GenContFract.terminates_iff_rat v
