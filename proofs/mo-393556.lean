import OMAStatements.S_mo_393556

theorem OMA.solution : type_of% @OMA.S_mo_393556.main := by
  constructor
  · intro w
    constructor
    · rintro ⟨z,hz,rfl⟩
      refine ⟨Complex.exp_ne_zero _, ?_⟩
      rw [Complex.norm_exp]
      exact (Real.exp_le_one_iff).mpr hz
    · rintro ⟨hn,hw⟩
      refine ⟨Complex.log w, ?_, Complex.exp_log hn⟩
      rw [Complex.log_re]
      exact Real.log_nonpos (norm_nonneg _) hw
  · intro z n
    exact (Complex.exp_periodic.int_mul n) z
