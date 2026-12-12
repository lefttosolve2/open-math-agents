import OMAStatements.S_mse_3098037
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3098037.main := by
  constructor
  · have hi := tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hnum := (tendsto_const_nhds (x := (1 : ℝ))).sub (hi.pow 2)
    have hden := (tendsto_const_nhds (x := (2 : ℝ))).add ((hi.pow 2).const_mul 3)
    have h := hnum.div hden (by norm_num)
    have e : ((1 : ℝ) - 0 ^ 2) / (2 + 3 * 0 ^ 2) = 1 / 2 := by norm_num
    rw [e] at h
    refine h.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by
      have : (0 : ℝ) < n := by exact_mod_cast hn
      exact this.ne'
    simp only [Pi.div_apply]
    first | (field_simp; ring) | field_simp
  · have h1 : Filter.Tendsto (fun n : ℕ => (n : ℝ) + 1) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
    have h2 := tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp h1)
    refine h2.congr (fun n => ?_)
    simp [Function.comp, one_div]
