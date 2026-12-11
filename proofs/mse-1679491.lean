import OMAStatements.S_mse_1679491
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1679491.main := by
  constructor
  · exact ⟨1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · rintro t ⟨x, y, hx, hy, hs, rfl⟩
    have d1 : (0 : ℝ) < 1 + y ^ 2 := by positivity
    have d2 : (0 : ℝ) < 1 + x ^ 2 := by positivity
    have hp : x * y ≤ 1 := by nlinarith [sq_nonneg (x - y)]
    have hp0 : 0 ≤ x * y := mul_nonneg hx hy
    rw [div_add_div _ _ d1.ne' d2.ne', le_div_iff₀ (mul_pos d1 d2)]
    have hy' : y = 2 - x := by linarith
    subst hy'
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - x * (2 - x)) (by linarith : (0 : ℝ) ≤ 5 + x * (2 - x))]
