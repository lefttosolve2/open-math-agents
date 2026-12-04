import OMAStatements.S_mo_191179

-- Problem: mo-191179
-- Upstream: formal-conjectures statements/mo-191179.lean (declaration OMA.S_mo_191179.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Explicit partial derivatives of C x^2 - A y^2 by HasDerivAt on monomials; the mixed second derivatives are constants.
-/

theorem OMA.solution : type_of% @OMA.S_mo_191179.main := by
  intro A B C hA
  refine ⟨?_, fun x y => ⟨?_, ?_⟩, fun x y => ⟨?_, hasDerivAt_const y (2 * C * x), ?_⟩, by ring, ?_⟩
  · simp only [OMA.S_mo_191179.u]; fun_prop
  · exact (((hasDerivAt_pow 2 x).const_mul C).sub_const (A * y ^ 2)).congr_deriv
      (by first | (norm_num; ring) | ring | (simp; ring))
  · exact (((hasDerivAt_pow 2 y).const_mul A).const_sub (C * x ^ 2)).congr_deriv
      (by first | (norm_num; ring) | ring | (simp; ring))
  · simpa using (hasDerivAt_id x).const_mul (2 * C)
  · simpa using (hasDerivAt_id y).const_mul (-2 * A)
  · simp only [OMA.S_mo_191179.u]
    intro h; apply hA; norm_num at h; linarith
