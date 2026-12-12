import OMAStatements.S_mse_2878025
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2878025.main := by
  have hi := tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h := ((tendsto_const_nhds (x := (1 : ℝ))).div ((tendsto_const_nhds (x := (2 : ℝ))).add hi) (by norm_num)).add (hi.pow 3)
  refine (h.congr' ?_).cauchySeq
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h2 : (2 : ℝ) * n + 1 ≠ 0 := by positivity
  have h3 : (2 : ℝ) + (n : ℝ)⁻¹ ≠ 0 := by positivity
  simp only [Pi.div_apply]
  first | (field_simp; ring) | field_simp
