import OMAStatements.S_mo_449465

open Matrix OMA.S_mo_449465

theorem OMA.solution : type_of% @OMA.S_mo_449465.main := by
  constructor
  · refine ⟨1, (2 : ℚ) • 1, isUnit_one, ?_, ?_, ?_, ?_⟩
    · refine isUnit_iff_exists_inv.mpr ⟨(1 / 2 : ℚ) • 1, ?_⟩
      norm_num [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    · simp
    · simp [Matrix.smul_mul, Matrix.mul_smul]
    · simp [Matrix.smul_mul]
  · rintro ⟨a, b, h⟩
    have h' := congrArg (fun M : Mat => M 1 0) h
    norm_num [OMA.S_mo_449465.gauge, mulT, Matrix.mul_apply, Fin.sum_univ_two] at h'
