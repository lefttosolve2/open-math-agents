import OMAStatements.S_mse_675438
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_675438.main := by
  intro a c d ha hc hd h
  have hfac : (d + a) * ((a ^ 2 - c ^ 2) * d + a * (a ^ 2 + c ^ 2)) = 0 := by linear_combination h
  have h2 : (a ^ 2 - c ^ 2) * d + a * (a ^ 2 + c ^ 2) = 0 := by
    rcases mul_eq_zero.mp hfac with h1 | h1
    · linarith
    · exact h1
  have hpos : 0 < (c ^ 2 - a ^ 2) * d := by nlinarith [mul_pos ha (show (0:ℝ) < a ^ 2 + c ^ 2 by positivity)]
  have hc2 : 0 < c ^ 2 - a ^ 2 := by nlinarith [hpos, hd]
  have hac : a < c := by nlinarith [hc2, ha, hc]
  have hlt : a / c * (a / c) < 1 := by
    rw [div_mul_div_comm, div_lt_one (by positivity)]
    nlinarith [hc2]
  have hden : (1 : ℝ) - a / c * (a / c) ≠ 0 := (by linarith : (0 : ℝ) < 1 - a / c * (a / c)).ne'
  rw [two_mul, Real.arctan_add hlt]
  congr 1
  rw [div_eq_div_iff hc.ne' hden]
  set t := a / c with ht
  have hat : a = t * c := by rw [ht, div_mul_cancel₀ a hc.ne']
  rw [hat] at h2
  have h3 : (t ^ 2 - 1) * d + t * c * (t ^ 2 + 1) = 0 := by
    have hcz : c ^ 2 ≠ 0 := by positivity
    have h4 : c ^ 2 * ((t ^ 2 - 1) * d + t * c * (t ^ 2 + 1)) = 0 := by linear_combination h2
    rcases mul_eq_zero.mp h4 with h5 | h5
    · exact absurd h5 hcz
    · exact h5
  rw [hat]
  linear_combination (-1 : ℝ) * h3
