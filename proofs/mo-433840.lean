import OMAStatements.S_mo_433840

theorem OMA.solution : type_of% @OMA.S_mo_433840.main := by
  refine ⟨by simp, fun b hb h => ?_⟩
  rw [← mul_inv, Complex.star_def, Complex.mul_conj] at h
  have h2 : ((Complex.normSq b : ℝ) : ℂ) = -1 := by
    have := congrArg (·⁻¹) h
    simpa using this
  have h3 := congrArg Complex.re h2
  simp at h3
  linarith [Complex.normSq_nonneg b]
