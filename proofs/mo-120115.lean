import OMAStatements.S_mo_120115

-- Problem: mo-120115
-- Upstream: formal-conjectures statements/mo-120115.lean (declaration OMA.S_mo_120115.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. the length of (0,1] is 1, and the integral of t^(-2) over (1,inf) is 1 (integral_Ioi_rpow_of_lt).
-/

theorem OMA.solution : type_of% @OMA.S_mo_120115.main := by
  refine ⟨by simp, ?_⟩
  have e : (∫ t : ℝ in Set.Ioi (1 : ℝ), 1 / t ^ 2) = ∫ t : ℝ in Set.Ioi (1 : ℝ), t ^ (-2 : ℝ) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    have ht0 : (0 : ℝ) < t := lt_trans one_pos ht
    rw [Real.rpow_neg ht0.le, Real.rpow_two, one_div]
  rw [e, integral_Ioi_rpow_of_lt (by norm_num) one_pos]
  norm_num
