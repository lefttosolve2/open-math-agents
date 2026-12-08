import OMAStatements.S_mse_1022218
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1022218.main := by
  have hq : Filter.Tendsto (fun x : ℝ => x ^ 2 / 100) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
    have h : Filter.Tendsto (fun x : ℝ => x ^ 2 / 100) (nhds 0) (nhds ((0 : ℝ) ^ 2 / 100)) :=
      ((continuous_pow 2).div_const (100 : ℝ)).tendsto 0
    have e : (0 : ℝ) ^ 2 / 100 = 0 := by norm_num
    rw [e] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ hq
  have hb : ∀ᶠ x in nhds (0 : ℝ), |x| ≤ 1 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with x hx
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
    exact hx.le
  filter_upwards [nhdsWithin_le_nhds hb, self_mem_nhdsWithin] with x hx1 hx0
  have hx0' : x ≠ 0 := hx0
  have hb5 := Real.sin_bound hx1
  have hx3 : 0 < |x| ^ 3 := pow_pos (abs_pos.mpr hx0') 3
  rw [Real.norm_eq_abs, abs_div, abs_pow, div_le_iff₀ hx3]
  have e : Real.sin x - x + x ^ 3 / 6 = Real.sin x - (x - x ^ 3 / 6) := by ring
  rw [e]
  calc |Real.sin x - (x - x ^ 3 / 6)| ≤ |x| ^ 5 / 100 := hb5
    _ = x ^ 2 / 100 * |x| ^ 3 := by
      rw [show |x| ^ 5 = |x| ^ 2 * |x| ^ 3 by ring, sq_abs]
      ring
