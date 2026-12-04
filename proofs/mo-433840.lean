import OMAStatements.S_mo_433840

-- Problem: mo-433840
-- Upstream: formal-conjectures statements/mo-433840.lean (declaration OMA.S_mo_433840.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. b^-1 (conj b)^-1 = 1 / normSq b, a positive real.
-/

theorem OMA.solution : type_of% @OMA.S_mo_433840.main := by
  refine ⟨by simp, ?_⟩
  intro b hb h
  rw [← mul_inv, Complex.star_def, Complex.mul_conj] at h
  have h2 : (Complex.normSq b : ℂ) = -1 := by
    have h3 := congrArg (·⁻¹) h
    simpa using h3
  have h4 := congrArg Complex.re h2
  simp only [Complex.ofReal_re, Complex.neg_re, Complex.one_re] at h4
  linarith [Complex.normSq_nonneg b]
