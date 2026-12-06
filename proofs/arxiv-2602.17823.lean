import OMAStatements.S_arxiv_2602_17823

-- Problem: Duality methods in stochastic optimal control
-- Upstream: formal-conjectures statements/arxiv-2602.17823.lean:0 (declaration OMA.S_arxiv_2602_17823.main)
-- Credit: @Heroic297 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_17823.main := by
  intro n K c h D _hK _hunit _hc _hcnn hDcont hd hDc x κ r hκ hr
  have hpath : ∀ q : ℝ, HasDerivAt (fun q : ℝ => x + q • κ) κ q := by
    intro q
    have h1 : HasDerivAt (fun q : ℝ => q • κ) κ q := by
      simpa using (hasDerivAt_id q).smul_const κ
    exact h1.const_add x
  have hcomp : ∀ q : ℝ, HasDerivAt (fun q : ℝ => h (x + q • κ)) (D (x + q • κ) κ) q := by
    intro q
    exact (hd (x + q • κ)).comp_hasDerivAt q (hpath q)
  have hpath_cont : Continuous (fun q : ℝ => x + q • κ) := by continuity
  have hDxq : Continuous (fun q : ℝ => D (x + q • κ)) := hDcont.comp hpath_cont
  have hcont : Continuous (fun q : ℝ => D (x + q • κ) κ) :=
    hDxq.clm_apply continuous_const
  have hintD : IntervalIntegrable (fun q : ℝ => D (x + q • κ) κ)
      MeasureTheory.volume 0 r :=
    hcont.intervalIntegrable 0 r
  have hftc : ∫ q in (0:ℝ)..r, D (x + q • κ) κ = h (x + r • κ) - h x := by
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun q => h (x + q • κ)) (f' := fun q => D (x + q • κ) κ)
      (fun q _ => hcomp q) hintD
    simpa using h1
  refine ⟨?_, ?_⟩
  · have hsub : ∫ q in (0:ℝ)..r, (D (x + q • κ) κ - c κ) =
                (∫ q in (0:ℝ)..r, D (x + q • κ) κ) - ∫ _ in (0:ℝ)..r, c κ :=
      intervalIntegral.integral_sub hintD intervalIntegrable_const
    rw [hsub, hftc]
    simp [intervalIntegral.integral_const, smul_eq_mul]
  · have hmono : ∫ q in (0:ℝ)..r, (D (x + q • κ) κ - c κ) ≤
                  ∫ _ in (0:ℝ)..r, (0:ℝ) := by
      apply intervalIntegral.integral_mono_on hr
      · exact (hcont.sub continuous_const).intervalIntegrable 0 r
      · exact intervalIntegrable_const
      · intro q _
        have := hDc (x + q • κ) κ hκ
        linarith
    simpa using hmono
