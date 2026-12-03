import OMAStatements.S_arxiv_2602_17823
import Mathlib

open OMA.S_arxiv_2602_17823

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_17823.main := by
  intro n K c h D _ _ _ _ hDcont hDh hDle x κ r hκ hr
  have hderiv : ∀ q : ℝ, HasDerivAt (fun t : ℝ => h (x + t • κ) - t * c κ)
      (D (x + q • κ) κ - c κ) q := by
    intro q
    have hline : HasDerivAt (fun t : ℝ => x + t • κ) κ q := by
      have h1 : HasDerivAt (fun t : ℝ => t • κ) ((1 : ℝ) • κ) q := (hasDerivAt_id q).smul_const κ
      rw [one_smul] at h1
      exact h1.const_add x
    have hcomp : HasDerivAt (fun t : ℝ => h (x + t • κ)) (D (x + q • κ) κ) q :=
      (hDh (x + q • κ)).comp_hasDerivAt q hline
    have hlin : HasDerivAt (fun t : ℝ => t * c κ) (c κ) q := by
      simpa using (hasDerivAt_id q).mul_const (c κ)
    exact hcomp.sub hlin
  have hcont : Continuous (fun q : ℝ => D (x + q • κ) κ - c κ) := by
    have h1 : Continuous (fun q : ℝ => D (x + q • κ)) :=
      hDcont.comp (continuous_const.add (continuous_id.smul continuous_const))
    exact (h1.clm_apply continuous_const).sub continuous_const
  have hftc : (∫ q in (0 : ℝ)..r, (D (x + q • κ) κ - c κ)) =
      (h (x + r • κ) - r * c κ) - (h (x + (0 : ℝ) • κ) - 0 * c κ) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun q _ => hderiv q)
      (hcont.intervalIntegrable 0 r)
  constructor
  · rw [hftc]; simp; ring
  · have hnn : 0 ≤ ∫ q in (0 : ℝ)..r, -(D (x + q • κ) κ - c κ) := by
      refine intervalIntegral.integral_nonneg hr fun q _ => ?_
      linarith [hDle (x + q • κ) κ hκ]
    rw [intervalIntegral.integral_neg] at hnn
    linarith
