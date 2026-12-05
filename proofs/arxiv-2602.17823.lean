import OMAStatements.S_arxiv_2602_17823
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_17823.main := by
  intro n K c h D hK hnorm hc hc0 hD hh hle x κ r hκ hr
  have hderiv : ∀ q : ℝ, HasDerivAt (fun q : ℝ => h (x + q • κ)) (D (x + q • κ) κ) q := by
    intro q
    have h1 : HasDerivAt (fun q : ℝ => x + q • κ) κ q := by
      simpa using ((hasDerivAt_id q).smul_const κ).const_add x
    exact (hh (x + q • κ)).comp_hasDerivAt q h1
  have hcont : Continuous (fun q : ℝ => D (x + q • κ) κ) := by
    have h2 : Continuous (fun q : ℝ => D (x + q • κ)) := hD.comp (by fun_prop)
    exact h2.clm_apply continuous_const
  have hint : ∫ q in (0:ℝ)..r, D (x + q • κ) κ = h (x + r • κ) - h x := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun q _ => hderiv q)
      (hcont.intervalIntegrable _ _)]
    simp
  constructor
  · rw [intervalIntegral.integral_sub (hcont.intervalIntegrable _ _) intervalIntegrable_const,
      hint]
    simp
  · have h3 : ∫ q in (0:ℝ)..r, (D (x + q • κ) κ - c κ) ≤ ∫ q in (0:ℝ)..r, (0:ℝ) := by
      apply intervalIntegral.integral_mono_on hr
      · exact (hcont.sub continuous_const).intervalIntegrable _ _
      · exact intervalIntegrable_const
      · intro q _
        linarith [hle (x + q • κ) κ hκ]
    simpa using h3
