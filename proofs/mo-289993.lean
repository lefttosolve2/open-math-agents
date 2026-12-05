import OMAStatements.S_mo_289993

-- Problem: mo-289993
-- Upstream: formal-conjectures statements/mo-289993.lean (declaration OMA.S_mo_289993.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Take x = eps/2 and a = 4/(3 eps); derivatives of polynomials.
-/

theorem OMA.solution : type_of% @OMA.S_mo_289993.main := by
  intro ε hε
  refine ⟨4 / (3 * ε), ε / 2, by linarith, by linarith, ?_, ?_, ?_⟩
  · exact ((hasDerivAt_pow 2 (0:ℝ)).sub ((hasDerivAt_pow 3 (0:ℝ)).const_mul (4 / (3 * ε)))).congr_deriv (by norm_num)
  · exact ((hasDerivAt_pow 2 (ε / 2)).sub ((hasDerivAt_pow 3 (ε / 2)).const_mul (4 / (3 * ε)))).congr_deriv
      (by first | (norm_num; field_simp; ring) | (field_simp; ring) | (norm_num; field_simp) | field_simp)
  · exact (((hasDerivAt_id' (0:ℝ)).const_mul 2).sub ((hasDerivAt_pow 2 (0:ℝ)).const_mul (3 * (4 / (3 * ε))))).congr_deriv
      (by norm_num)
