import OMAStatements.S_mse_1591800
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1591800.main := by
  intro a b c ha hb hc hs
  have h1 : 9 * (a * b * c) ≤ (a + b + c) * (a * b + b * c + c * a) := by
    nlinarith [mul_nonneg hc.le (sq_nonneg (a - b)), mul_nonneg ha.le (sq_nonneg (b - c)), mul_nonneg hb.le (sq_nonneg (c - a))]
  have hs0 : (0:ℝ) ≤ a + b + c := by linarith
  have h2 : 27 * (a * b * c) ≤ (a + b + c) ^ 3 := by
    nlinarith [mul_nonneg hs0 (sq_nonneg (a - b)), mul_nonneg hs0 (sq_nonneg (b - c)), mul_nonneg hs0 (sq_nonneg (c - a)), mul_nonneg ha.le (sq_nonneg (b - c)), mul_nonneg hb.le (sq_nonneg (c - a)), mul_nonneg hc.le (sq_nonneg (a - b))]
  rw [hs] at h1 h2
  have hp : 0 < a * b * c := by positivity
  have e : (1 / a + 1) * (1 / b + 1) * (1 / c + 1) = (1 + a) * (1 + b) * (1 + c) / (a * b * c) := by
    first | (field_simp; ring) | field_simp
  rw [e, le_div_iff₀ hp]
  nlinarith
