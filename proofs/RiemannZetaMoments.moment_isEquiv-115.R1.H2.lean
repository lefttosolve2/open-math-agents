import OMAReductions.R_RiemannZetaMoments_moment_isEquiv_115_R1

-- Step RiemannZetaMoments.moment_isEquiv-115.R1.H2: hypothesis H2 of reduction RiemannZetaMoments.moment_isEquiv-115.R1
-- Credit: @IgorShishkin12
-- H2 := (∏ j ∈ Finset.range 4, (j ! : ℝ) / (j + 4) !) = (24024 : ℝ) / 16 !

theorem OMA.solution : OMA.R_RiemannZetaMoments_moment_isEquiv_115_R1.H2 := by
  unfold OMA.R_RiemannZetaMoments_moment_isEquiv_115_R1.H2
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
    Finset.prod_range_zero]
  norm_num
