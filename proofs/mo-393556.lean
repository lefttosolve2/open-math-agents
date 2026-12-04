import OMAStatements.S_mo_393556

theorem OMA.solution : type_of% @OMA.S_mo_393556.main := by
  constructor
  · intro w
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨Complex.exp_ne_zero z, ?_⟩
      rw [Complex.norm_exp]
      exact Real.exp_le_one_iff.mpr hz
    · rintro ⟨hw0, hw1⟩
      refine ⟨Complex.log w, ?_, Complex.exp_log hw0⟩
      rw [Complex.log_re]
      exact Real.log_nonpos (norm_nonneg w) hw1
  · intro z n
    rw [Complex.exp_add]
    have hper : Complex.exp ((n : ℂ) * (2 * ↑Real.pi * Complex.I)) = 1 :=
      Complex.exp_int_mul_two_pi_mul_I n
    rw [hper, mul_one]
