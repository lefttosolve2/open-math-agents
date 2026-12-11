import OMAStatements.S_mo_413968

theorem OMA.solution : type_of% @OMA.S_mo_413968.main := fun c φ hφ =>
  ⟨hφ.const_mul _, fun z => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, ← mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
    ring_nf
    simp⟩
