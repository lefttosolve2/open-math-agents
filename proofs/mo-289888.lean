import OMAStatements.S_mo_289888

theorem OMA.solution : type_of% @OMA.S_mo_289888.main := by
  intro n x y hxy
  have h := norm_add_sq_real x y
  simp only [sq, hxy] at h
  linarith
