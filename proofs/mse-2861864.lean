import OMAStatements.S_mse_2861864
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2861864.main := by
  have hi := tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hnum := ((tendsto_const_nhds (x := (2 : ℝ))).sub (hi.const_mul 3)).add ((hi.pow 2).const_mul 5)
  have hden := ((hi.pow 2).const_mul 9).sub (tendsto_const_nhds (x := (1 : ℝ)))
  have h := hnum.div hden (by norm_num)
  have e : ((2 : ℝ) - 3 * 0 + 5 * 0 ^ 2) / (9 * 0 ^ 2 - 1) = -2 := by norm_num
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 3] with n hn
  have hn3 : (3 : ℝ) < n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by
    have : (0 : ℝ) < n := by linarith
    exact this.ne'
  have hd : (9 : ℝ) - (n : ℝ) ^ 2 ≠ 0 := ne_of_lt (by nlinarith)
  simp only [Pi.div_apply]
  first | (field_simp; ring) | field_simp
