import OMAStatements.S_arxiv_2609_20685
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_20685.main := by
  intro N hN s ω hs hω u v hu hv
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have hpos : 0 < ω ^ 2 - s i ^ 2 := by nlinarith [hs i, hω i]
  have hc : 0 ≤ s i / (ω ^ 2 - s i ^ 2) := div_nonneg (hs i) hpos.le
  have hin : ‖inner ℂ (u i) (v i)‖ ≤ 1 := by
    have h := norm_inner_le_norm (𝕜 := ℂ) (u i) (v i)
    rw [hu.1 i, hv.1 i, mul_one] at h
    exact h
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc]
  calc s i / (ω ^ 2 - s i ^ 2) * ‖inner ℂ (u i) (v i)‖
      ≤ s i / (ω ^ 2 - s i ^ 2) * 1 := mul_le_mul_of_nonneg_left hin hc
    _ = s i / (ω ^ 2 - s i ^ 2) := mul_one _
    _ ≤ ω / (ω ^ 2 - s i ^ 2) := (div_le_div_iff_of_pos_right hpos).mpr (hω i).le
