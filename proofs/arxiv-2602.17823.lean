import OMAStatements.S_arxiv_2602_17823

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_17823.main := by
  intro n K c h D _ _ _ _ hD hderiv hbound x κ r hκ hr
  have hline (q : ℝ) :
      HasDerivAt (fun q : ℝ => x + q • κ) κ q := by
    simpa using (((hasDerivAt_id q).smul_const κ).const_add x)
  have hcomp (q : ℝ) :
      HasDerivAt (fun q : ℝ => h (x + q • κ) - q * c κ)
        (D (x + q • κ) κ - c κ) q := by
    have halong : HasDerivAt (fun q : ℝ => h (x + q • κ)) (D (x + q • κ) κ) q :=
      (hderiv (x + q • κ)).comp_hasDerivAt q (hline q)
    have hcost : HasDerivAt (fun q : ℝ => q * c κ) (c κ) q := by
      simpa only [one_mul] using (hasDerivAt_id' q).mul_const (c κ)
    exact halong.fun_sub hcost
  have hcont : Continuous (fun q : ℝ => D (x + q • κ) κ - c κ) :=
    ((hD.comp (continuous_const.add (continuous_id.smul continuous_const))).clm_apply
      continuous_const).sub continuous_const
  have hvalue := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := r) (fun q _ => hcomp q) (hcont.intervalIntegrable 0 r)
  constructor
  · rw [hvalue]
    simp only [zero_smul, add_zero, zero_mul, sub_zero]
    ring
  · have hnonneg : 0 ≤ ∫ q in (0 : ℝ)..r, -(D (x + q • κ) κ - c κ) :=
      intervalIntegral.integral_nonneg_of_forall hr
        (fun q => neg_nonneg.mpr (sub_nonpos.mpr (hbound (x + q • κ) κ hκ)))
    simpa only [intervalIntegral.integral_neg, neg_nonneg] using hnonneg
