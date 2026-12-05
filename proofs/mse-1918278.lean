import OMAStatements.S_mse_1918278
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1918278.main := by
  intro a b c p q r ha hb hc h1 h2 h3 hp hq hr
  have hk1 : a ^ 2 + b ^ 2 - c ^ 2 ≤ 2 * a * b := by
    nlinarith [mul_pos (show 0 < c - a + b by linarith) (show 0 < c + a - b by linarith)]
  have hk2 : -(2 * a * b) ≤ a ^ 2 + b ^ 2 - c ^ 2 := by
    nlinarith [mul_pos (show 0 < a + b - c by linarith) (show 0 < a + b + c by linarith)]
  rcases le_total 0 ((p - r) * (q - r)) with h | h
  · nlinarith [mul_le_mul_of_nonneg_right hk1 h, sq_nonneg (a * (p - r) - b * (q - r))]
  · nlinarith [mul_le_mul_of_nonpos_right hk2 h, sq_nonneg (a * (p - r) + b * (q - r))]
