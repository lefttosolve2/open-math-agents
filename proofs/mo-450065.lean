import OMAStatements.S_mo_450065

open Set in
theorem OMA.solution : type_of% @OMA.S_mo_450065.main := by
  simp only
  refine ⟨by norm_num, by norm_num, fun t ht => ?_⟩
  have hmax : max (t - 1) 0 = 0 := max_eq_right (by linarith [ht.2])
  rw [hmax]
  refine ⟨by norm_num, ?_⟩
  have := ((hasDerivAt_id t).const_mul (9 / 4 : ℝ)).const_sub (1 / 2 : ℝ)
  exact this.congr_deriv (by norm_num)
