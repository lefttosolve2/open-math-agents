import OMAReductions.R_RiemannZetaMoments_moment_isEquiv_R1

theorem OMA.solution : OMA.R_RiemannZetaMoments_moment_isEquiv_R1.H1 := by
  refine ⟨1, zero_lt_one, Filter.EventuallyEq.isEquivalent ?_⟩
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
  simp [RiemannZetaMoments.moment, intervalIntegral.integral_const, hT.ne']
