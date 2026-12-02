import OMAStatements.S_mo_347216

theorem OMA.solution : type_of% @OMA.S_mo_347216.main := by
  intro n A
  exact Matrix.mul_adjugate A
