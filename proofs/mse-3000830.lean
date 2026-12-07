import OMAStatements.S_mse_3000830
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3000830.main := by
  have h : Filter.Tendsto (fun n : ℕ => 1 / (n : ℝ)) Filter.atTop (nhds 0) := tendsto_one_div_atTop_nhds_zero_nat
  have h2 : Filter.Tendsto (fun n : ℕ => (1 / (n : ℝ) + 3 * (1 / (n : ℝ)) ^ 2) / (1 - 3 * (1 / (n : ℝ)) ^ 2)) Filter.atTop (nhds ((0 + 3 * 0 ^ 2) / (1 - 3 * 0 ^ 2))) :=
    (h.add ((h.pow 2).const_mul 3)).div (tendsto_const_nhds.sub ((h.pow 2).const_mul 3)) (by norm_num)
  rw [show ((0 : ℝ) + 3 * 0 ^ 2) / (1 - 3 * 0 ^ 2) = 0 by norm_num] at h2
  refine h2.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← div_div_div_cancel_right₀ (pow_ne_zero 2 hn0) ((n : ℝ) + 3) ((n : ℝ) ^ 2 - 3)]
  congr 1 <;> field_simp <;> ring
