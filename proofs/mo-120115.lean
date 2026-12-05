import OMAStatements.S_mo_120115

-- Credit: @cjchaffin

theorem OMA.solution : type_of% @OMA.S_mo_120115.main := by
  refine ⟨by simp, ?_⟩
  have h : ∫ t : ℝ in Set.Ioi (1:ℝ), 1/t^2 = ∫ t : ℝ in Set.Ioi (1:ℝ), t ^ (-2:ℝ) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    have : (0:ℝ) < t := lt_trans one_pos ht
    simp [Real.rpow_neg this.le]
  rw [h, integral_Ioi_rpow_of_lt (by norm_num) one_pos]
  norm_num
