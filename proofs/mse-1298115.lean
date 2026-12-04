import OMAStatements.S_mse_1298115
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1298115.main := by
  intro a b c ha hb hc h
  have hp0 : 0 < a + b + c := by positivity
  have hs0 : 0 < a * b + b * c + c * a := by positivity
  have hp : a * b * c * (a + b + c) = a + b + c := by rw [h, one_mul]
  have h1 : 3 * (a + b + c) ≤ (a * b + b * c + c * a) ^ 2 := by
    nlinarith [hp, sq_nonneg (a * b - b * c), sq_nonneg (b * c - c * a), sq_nonneg (c * a - a * b)]
  have h2 : 3 * (a * b + b * c + c * a) ≤ (a + b + c) ^ 2 := by
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
  generalize a * b + b * c + c * a = s at h1 h2 hs0 ⊢
  generalize a + b + c = p at h1 h2 hp0
  have h3 : (3 * p) ^ 2 ≤ (s ^ 2) ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
  have h4 : 27 * s ≤ s ^ 4 := by nlinarith [h3, h2]
  have h5 : (0 : ℝ) < s ^ 2 + 3 * s + 9 := by nlinarith [hs0, sq_nonneg s]
  nlinarith [h4, mul_pos hs0 h5]
