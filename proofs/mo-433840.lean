import OMAStatements.S_mo_433840

theorem OMA.solution : type_of% @OMA.S_mo_433840.main := by
  refine ⟨by simp, fun b hb h => ?_⟩
  have hs : star b ≠ 0 := by simpa using hb
  have h2 : b * star b = -1 := by
    have : (b * star b)⁻¹ = -1 := by rw [mul_inv]; exact h
    have := congrArg (·⁻¹) this
    simpa using this
  rw [Complex.star_def, Complex.mul_conj] at h2
  have h3 := congrArg Complex.re h2
  simp at h3
  linarith [Complex.normSq_nonneg b]
