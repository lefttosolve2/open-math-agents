import OMAStatements.S_mo_362083

theorem OMA.solution : type_of% @OMA.S_mo_362083.main := by
  have h : Real.exp (-Real.log 2) = (1:ℝ)/2 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  rw [h]
  norm_num [← Real.exp_add]
  exact (ne_of_lt (Real.exp_lt_one_iff.mpr (by norm_num : (-2:ℝ)<0))).symm
