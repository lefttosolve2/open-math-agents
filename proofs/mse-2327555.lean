import OMAStatements.S_mse_2327555
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2327555.main := by
  intro a b c d hb
  have h1 : Filter.Tendsto (fun n : ℕ => (a + c * (1 / (n : ℝ))) / (b + d * (1 / (n : ℝ)))) Filter.atTop (nhds ((a + c * 0) / (b + d * 0))) :=
    (tendsto_const_nhds.add (tendsto_one_div_atTop_nhds_zero_nat.const_mul c)).div
      (tendsto_const_nhds.add (tendsto_one_div_atTop_nhds_zero_nat.const_mul d)) (by simpa using hb)
  rw [mul_zero, mul_zero, add_zero, add_zero] at h1
  refine h1.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← div_div_div_cancel_right₀ hn0 (a * n + c) (b * n + d)]
  congr 1
  · field_simp
  · field_simp
