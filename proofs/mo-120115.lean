import OMAStatements.S_mo_120115

theorem OMA.solution : type_of% @OMA.S_mo_120115.main := by
  constructor
  · simp
  · have h := integral_Ioi_rpow_of_lt (show (-2:ℝ) < -1 by norm_num) (show (0:ℝ) < 1 by norm_num)
    norm_num at h
    refine Eq.trans (MeasureTheory.setIntegral_congr_fun (measurableSet_Ioi (a := (1:ℝ)))
      (fun t _ => ?_)) h
    rw [one_div]
