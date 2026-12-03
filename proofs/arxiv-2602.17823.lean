import OMAStatements.S_arxiv_2602_17823

open OMA.S_arxiv_2602_17823 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2602_17823.main := by
  intro n K c h D _ _ _ _ hD hh hle x κ r hκ hr
  have hderiv : ∀ q : ℝ, HasDerivAt (fun q : ℝ => h (x + q • κ)) (D (x + q • κ) κ) q := by
    intro q
    have hline : HasDerivAt (fun q : ℝ => x + q • κ) κ q := by
      simpa using ((hasDerivAt_id q).smul_const κ).const_add x
    exact (hh (x + q • κ)).comp_hasDerivAt q hline
  have hcont : Continuous (fun q : ℝ => D (x + q • κ) κ) := by
    have h1 : Continuous (fun q : ℝ => D (x + q • κ)) :=
      hD.comp (continuous_const.add (continuous_id.smul continuous_const))
    exact h1.clm_apply continuous_const
  have hint : IntervalIntegrable (fun q : ℝ => D (x + q • κ) κ) MeasureTheory.volume 0 r :=
    hcont.intervalIntegrable _ _
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun q _ => hderiv q) hint
  have heq : (∫ q in (0 : ℝ)..r, (D (x + q • κ) κ - c κ)) =
      h (x + r • κ) - h x - r * c κ := by
    rw [intervalIntegral.integral_sub hint intervalIntegrable_const, hFTC,
      intervalIntegral.integral_const]
    simp
  refine ⟨heq.symm, ?_⟩
  have h0 : 0 ≤ ∫ q in (0 : ℝ)..r, -(D (x + q • κ) κ - c κ) := by
    apply intervalIntegral.integral_nonneg hr
    intro q _
    have := hle (x + q • κ) κ hκ
    linarith
  rw [intervalIntegral.integral_neg] at h0
  linarith
