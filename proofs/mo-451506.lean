import OMAStatements.S_mo_451506

-- Credit: @cjchaffin

theorem OMA.solution : type_of% @OMA.S_mo_451506.main := by
  exact fun v => GenContFract.terminates_iff_rat v
