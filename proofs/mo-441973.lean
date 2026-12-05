import OMAStatements.S_mo_441973

-- Problem: mo-441973
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_441973.main := by
  refine ⟨by norm_num, ?_, ?_, fun x y => by ring⟩
  · exact ((((hasDerivAt_id (0:ℝ)).pow 2).mul ((hasDerivAt_id (0:ℝ)).sub_const 1)).const_sub ((0:ℝ)^2)).congr_deriv (by simp)
  · exact (((hasDerivAt_id (0:ℝ)).pow 2).sub_const ((0:ℝ)^2*(0-1))).congr_deriv (by simp)
