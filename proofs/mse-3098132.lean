import OMAStatements.S_mse_3098132
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3098132.main := by
  have hg : Filter.Tendsto (fun p : ℝ × ℝ => 3 / 2 * Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) (nhds (0, 0)) (nhds 0) := by
    have hc : Continuous (fun p : ℝ × ℝ => 3 / 2 * Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) :=
      continuous_const.mul (((continuous_fst.pow 2).add (continuous_snd.pow 2)).sqrt)
    have h0 := hc.tendsto (0, 0)
    simpa using h0
  refine squeeze_zero_norm (fun p => ?_) (hg.mono_left nhdsWithin_le_nhds)
  have hr0 : 0 ≤ Real.sqrt (p.1 ^ 2 + p.2 ^ 2) := Real.sqrt_nonneg _
  have hr2 : Real.sqrt (p.1 ^ 2 + p.2 ^ 2) ^ 2 = p.1 ^ 2 + p.2 ^ 2 := Real.sq_sqrt (by positivity)
  have hnum : |p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2| ≤ 3 / 2 * Real.sqrt (p.1 ^ 2 + p.2 ^ 2) ^ 2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (p.1 + p.2), sq_nonneg (p.1 - p.2), hr2]
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg hr0]
  rcases hr0.lt_or_eq with hpos | hzero
  · rw [div_le_iff₀ hpos]
    nlinarith
  · rw [← hzero, div_zero]
    norm_num
