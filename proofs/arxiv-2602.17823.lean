import OMAStatements.S_arxiv_2602_17823

-- Problem: Duality methods in stochastic optimal control
-- Upstream: formal-conjectures statements/arxiv-2602.17823.lean:0 (declaration OMA.S_arxiv_2602_17823.main)
-- Credit: @joehalloweenflorida (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_17823.main := by
  intro n K c h D hK hnorm hc hc0 hDc hh hDle x κ r hκ hr
  have hd : ∀ q : ℝ, HasDerivAt (fun q : ℝ => h (x + q • κ)) (D (x + q • κ) κ) q := by
    intro q
    have h1 : HasDerivAt (fun q : ℝ => x + q • κ) κ q := by
      simpa using ((hasDerivAt_id q).smul_const κ).const_add x
    exact (hh (x + q • κ)).comp_hasDerivAt q h1
  have hcont : Continuous fun q : ℝ => D (x + q • κ) κ :=
    (hDc.comp (continuous_const.add (continuous_id.smul continuous_const))).clm_apply
      continuous_const
  have hint : (∫ q in (0 : ℝ)..r, D (x + q • κ) κ) = h (x + r • κ) - h (x + (0 : ℝ) • κ) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun q _ => hd q) (hcont.intervalIntegrable _ _)
  constructor
  · rw [intervalIntegral.integral_sub (hcont.intervalIntegrable _ _) intervalIntegrable_const,
      hint, intervalIntegral.integral_const]
    simp
  · have h0 : 0 ≤ ∫ q in (0 : ℝ)..r, (c κ - D (x + q • κ) κ) :=
      intervalIntegral.integral_nonneg hr (fun u _ => sub_nonneg.mpr (hDle _ _ hκ))
    rw [← neg_nonneg, ← intervalIntegral.integral_neg]
    simpa [neg_sub] using h0
