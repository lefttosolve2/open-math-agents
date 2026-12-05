import OMAStatements.S_mse_2493834
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2493834.main := by
  intro a b ha hb h
  have hab : a * b ≤ 1 / 4 := by nlinarith [sq_nonneg (a - b)]
  have hs : a + 1 / a + (b + 1 / b) ≥ 5 := by
    have e : 1 / a + 1 / b = 1 / (a * b) := by
      rw [div_add_div _ _ ha.ne' hb.ne', show 1 * b + a * 1 = 1 by linarith]
    have h4 : 4 ≤ 1 / (a * b) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    linarith
  have hx : 0 < a + 1 / a := by positivity
  have hy : 0 < b + 1 / b := by positivity
  have hcube : ∀ x y : ℝ, 0 < x → 0 < y → (x + y) ^ 3 ≤ 4 * (x ^ 3 + y ^ 3) := fun x y hx hy => by
    nlinarith [mul_nonneg (add_pos hx hy).le (sq_nonneg (x - y))]
  have h5 := hcube _ _ hx hy
  have h6 : (5 : ℝ) ^ 3 ≤ (a + 1 / a + (b + 1 / b)) ^ 3 := pow_le_pow_left₀ (by norm_num) hs 3
  nlinarith [h5, h6]
