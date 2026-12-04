import OMAStatements.S_arxiv_2602_17823
import Mathlib

/-!
The function `q ↦ h (x + q • κ)` has derivative `D (x + q • κ) κ`, which is continuous in `q`, so
the fundamental theorem of calculus gives the first identity after subtracting the integral of the
constant `c κ`. The integrand `D (x + q • κ) κ - c κ` is nonpositive by the gradient constraint,
so its integral over `[0, r]` is nonpositive.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_17823.main := by
  intro n K c h D _ _ _ _ hDc hD hle x κ r hκ hr
  have hline : ∀ q : ℝ, HasDerivAt (fun q : ℝ => x + q • κ) κ q := by
    intro q
    have h0 := ((hasDerivAt_id' q).smul_const κ).const_add x
    rw [one_smul] at h0
    exact h0
  have hderiv : ∀ q : ℝ, HasDerivAt (fun q : ℝ => h (x + q • κ)) (D (x + q • κ) κ) q :=
    fun q => (hD (x + q • κ)).comp_hasDerivAt q (hline q)
  have hcont : Continuous fun q : ℝ => D (x + q • κ) κ :=
    (hDc.comp (continuous_const.add (continuous_id.smul continuous_const))).clm_apply
      continuous_const
  have hFTC : ∫ q in (0 : ℝ)..r, D (x + q • κ) κ = h (x + r • κ) - h (x + (0 : ℝ) • κ) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun q _ => hderiv q)
      (hcont.intervalIntegrable _ _)
  constructor
  · rw [intervalIntegral.integral_sub (hcont.intervalIntegrable _ _) intervalIntegrable_const,
      hFTC, intervalIntegral.integral_const, zero_smul, add_zero, sub_zero, smul_eq_mul]
  · have h2 : 0 ≤ ∫ q in (0 : ℝ)..r, -(D (x + q • κ) κ - c κ) :=
      intervalIntegral.integral_nonneg hr fun q _ =>
        neg_nonneg.mpr (sub_nonpos.mpr (hle _ κ hκ))
    rw [intervalIntegral.integral_neg] at h2
    linarith
