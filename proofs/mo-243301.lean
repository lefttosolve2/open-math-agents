import OMAStatements.S_mo_243301

theorem OMA.solution : type_of% @OMA.S_mo_243301.main := by
  intro lambda u₀
  constructor
  · simp
  constructor
  · intro t
    have h := ((((hasDerivAt_id (t : ℂ)).const_mul (Complex.I * lambda)).cexp).mul_const u₀).comp_ofReal
    simpa [mul_assoc, mul_comm, mul_left_comm] using h
  · intro t
    simp [norm_mul, Complex.norm_exp]