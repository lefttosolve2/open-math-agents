import OMAStatements.S_mo_433840

theorem OMA.solution : type_of% @OMA.S_mo_433840.main := by
  refine ⟨by simp, ?_⟩
  intro b hb h
  have hmul : b⁻¹ * (star b)⁻¹ = (((Complex.normSq b)⁻¹ : ℝ) : ℂ) := by
    rw [Complex.ofReal_inv, ← mul_inv, Complex.star_def, Complex.mul_conj]
  rw [hmul] at h
  have hpos : 0 < Complex.normSq b := Complex.normSq_pos.mpr hb
  have hre := congrArg Complex.re h
  simp only [Complex.ofReal_re, Complex.neg_re, Complex.one_re] at hre
  have hinv_pos : 0 < (Complex.normSq b)⁻¹ := inv_pos.mpr hpos
  linarith
