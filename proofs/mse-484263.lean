import OMAStatements.S_mse_484263
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_484263.main := by
  intro a b c ha hb hc h1
  have hp : 0 < a + b + c := by linarith
  have hq : 0 < a * b + b * c + c * a := by positivity
  have e : a * b * c * (a + b + c) = a + b + c := by rw [h1, one_mul]
  have hq2 : 3 * (a + b + c) ≤ (a * b + b * c + c * a) ^ 2 := by
    nlinarith [sq_nonneg (a * b - b * c), sq_nonneg (b * c - c * a), sq_nonneg (c * a - a * b)]
  have key : 0 ≤ (a + b + c) * (a * b + b * c + c * a) + 3 * (a * b + b * c + c * a) - 6 * (a + b + c) := by
    rcases le_or_gt 6 (a * b + b * c + c * a) with h6 | h6
    · nlinarith [mul_nonneg hp.le (sub_nonneg.2 h6)]
    · nlinarith [mul_nonneg (sub_nonneg.2 hq2) (by linarith : (0:ℝ) ≤ 6 - (a * b + b * c + c * a)), mul_nonneg hq.le (sq_nonneg (a * b + b * c + c * a - 3))]
  rw [div_le_iff₀ hq]
  have e2 : (1 + 3 / (a + b + c)) * (a * b + b * c + c * a) = (a * b + b * c + c * a) + 3 * (a * b + b * c + c * a) / (a + b + c) := by ring
  rw [e2]
  have e3 : 6 - (a * b + b * c + c * a) ≤ 3 * (a * b + b * c + c * a) / (a + b + c) := by
    rw [le_div_iff₀ hp]
    nlinarith [key]
  linarith
