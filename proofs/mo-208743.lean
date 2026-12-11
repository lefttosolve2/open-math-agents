import OMAStatements.S_mo_208743

/-! Whole problem `mo-208743`: the Gaussian integral over the positive half-line,
`∫ x in Ioi 0, exp (-x^2) = √π / 2`, is the `b = 1` case of `integral_gaussian_Ioi`. -/

theorem OMA.solution : type_of% @OMA.S_mo_208743.main := by
  simpa using integral_gaussian_Ioi 1