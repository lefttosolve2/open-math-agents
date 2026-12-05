import OMAStatements.S_mo_352172

-- Problem: mo-352172
-- Upstream: formal-conjectures statements/mo-352172.lean (declaration OMA.S_mo_352172.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Derivatives of polynomials.
-/

theorem OMA.solution : type_of% @OMA.S_mo_352172.main := by
  intro t x
  refine ⟨?_, ?_, ?_, by ring⟩
  · exact ((hasDerivAt_const t (x ^ 3)).sub (((hasDerivAt_id' t).const_mul 3).mul_const x)).congr_deriv (by ring)
  · exact ((hasDerivAt_pow 3 x).sub ((hasDerivAt_id' x).const_mul (3 * t))).congr_deriv
      (by first | (norm_num; ring) | norm_num | ring)
  · exact (((hasDerivAt_pow 2 x).const_mul 3).sub_const (3 * t)).congr_deriv
      (by first | (norm_num; ring) | norm_num | ring)
