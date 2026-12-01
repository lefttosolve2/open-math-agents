import OMAStatements.S_mo_135078

theorem OMA.solution : type_of% @OMA.S_mo_135078.main := by
  constructor
  · intro a ha T
    simpa using (integral_exp_mul_complex (a := 0) (b := T) (c := a) ha)
  · intro T
    simp