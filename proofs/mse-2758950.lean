import OMAStatements.S_mse_2758950
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2758950.main := by
  intro a b c ha hb hc hs
  have hP : 8 * (a * b * c) ≤ (a + b) * (b + c) * (c + a) := by
    nlinarith [mul_nonneg ha.le (sq_nonneg (b - c)), mul_nonneg hb.le (sq_nonneg (c - a)), mul_nonneg hc.le (sq_nonneg (a - b))]
  have hs0 : (0:ℝ) ≤ a + b + c := by linarith
  have h27 : 27 * (a * b * c) ≤ (a + b + c) ^ 3 := by
    nlinarith [mul_nonneg hs0 (sq_nonneg (a - b)), mul_nonneg hs0 (sq_nonneg (b - c)), mul_nonneg hs0 (sq_nonneg (c - a)), mul_nonneg ha.le (sq_nonneg (b - c)), mul_nonneg hb.le (sq_nonneg (c - a)), mul_nonneg hc.le (sq_nonneg (a - b))]
  rw [hs] at h27
  have hp : 0 < a * b * c := by positivity
  have e : (1 / a + 1 / (b * c)) * (1 / b + 1 / (c * a)) * (1 / c + 1 / (a * b)) = ((a + b) * (b + c) * (c + a)) ^ 2 / (a * b * c) ^ 3 := by
    have ha' : a = 1 - b - c := by linarith
    subst ha'
    have hne : (1 - b - c) ≠ 0 := ha.ne'
    have hbne : b ≠ 0 := hb.ne'
    have hcne : c ≠ 0 := hc.ne'
    first | (field_simp; ring) | field_simp
  rw [e, le_div_iff₀ (by positivity)]
  have hP0 : 0 ≤ 8 * (a * b * c) := by positivity
  nlinarith [mul_le_mul hP hP hP0 (by positivity), mul_nonneg (sq_nonneg (a * b * c)) (by linarith : (0:ℝ) ≤ 1 - 27 * (a * b * c))]
