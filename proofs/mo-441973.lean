import OMAStatements.S_mo_441973

theorem OMA.solution : type_of% @OMA.S_mo_441973.main := by
  refine ⟨by norm_num, ?_, ?_, fun x y => by ring⟩
  · have h := ((hasDerivAt_id (0:ℝ)).pow 2).mul ((hasDerivAt_id (0:ℝ)).sub_const 1)
    have h2 := h.const_sub ((0:ℝ) ^ 2)
    exact h2.congr_deriv (by simp)
  · have h := ((hasDerivAt_id (0:ℝ)).pow 2).sub_const ((0:ℝ) ^ 2 * (0 - 1))
    exact h.congr_deriv (by simp)
