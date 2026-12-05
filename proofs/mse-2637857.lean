import OMAStatements.S_mse_2637857
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2637857.main := by
  intro x hx
  have hx0 : 0 < x := by linarith
  have ht0 : 0 ≤ Real.pi / x := by positivity
  have ht1 : Real.pi / x ≤ Real.pi / 2 := div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hx
  have hs := Real.mul_le_sin ht0 ht1
  have h2 : 2 / Real.pi * (Real.pi / x) = 2 / x := by field_simp
  rw [h2] at hs
  have hc : Real.cos (2 * Real.pi / x) = 1 - 2 * Real.sin (Real.pi / x) ^ 2 := by
    rw [show 2 * Real.pi / x = 2 * (Real.pi / x) by ring, Real.cos_two_mul, Real.cos_sq']
    ring
  rw [hc]
  have h2x : 0 < 2 / x := by positivity
  have hsq : (2 / x) ^ 2 ≤ Real.sin (Real.pi / x) ^ 2 := pow_le_pow_left₀ h2x.le hs 2
  have he : (2 / x) ^ 2 = 4 * (1 / x ^ 2) := by ring
  have hx2 : 0 < 1 / x ^ 2 := by positivity
  linarith
