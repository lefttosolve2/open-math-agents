import OMAStatements.S_mse_4400204
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4400204.main := by
  intro a
  have h1 : Filter.Tendsto (fun n : ℕ => Real.sqrt (1 + a ^ 2 * ((n : ℝ)⁻¹) ^ 2)) Filter.atTop (nhds 1) := by
    have hi := tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)
    have h2 := ((hi.pow 2).const_mul (a ^ 2)).const_add 1
    rw [show (1 : ℝ) + a ^ 2 * 0 ^ 2 = 1 by ring] at h2
    have h3 := h2.sqrt
    rwa [Real.sqrt_one] at h3
  refine h1.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [show Real.sqrt ((n : ℝ) ^ 2 + a ^ 2) / n = Real.sqrt ((n : ℝ) ^ 2 + a ^ 2) / Real.sqrt ((n : ℝ) ^ 2) by rw [Real.sqrt_sq hn'.le],
    ← Real.sqrt_div' _ (by positivity)]
  congr 1
  field_simp
