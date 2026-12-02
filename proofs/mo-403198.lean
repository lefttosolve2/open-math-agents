import OMAStatements.S_mo_403198

theorem OMA.solution : type_of% @OMA.S_mo_403198.main := by
  refine ⟨1, by norm_num, ?_, by norm_num⟩
  have h := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
  have h2 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  rw [Nat.cast_one, Real.lt_log_iff_exp_lt (by norm_num)]
  exact h2
