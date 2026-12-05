import OMAStatements.S_mse_3673167
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3673167.main := by
  intro a b c ha hb hc h
  have ha' : a ≠ 0 := ha.ne'
  have hb' : b ≠ 0 := hb.ne'
  have hc' : c ≠ 0 := hc.ne'
  have habc : 0 < a * b * c := by positivity
  have h1 : a * b + b * c + c * a = (a * b + b * c + c * a) * (a + b + c) := by rw [h, mul_one]
  have key : a * b + b * c + c * a ≤ 3 * a * b * c + 2 * (a ^ 3 + b ^ 3 + c ^ 3) := by
    nlinarith [mul_nonneg (add_pos ha hb).le (sq_nonneg (a - b)), mul_nonneg (add_pos hb hc).le (sq_nonneg (b - c)), mul_nonneg (add_pos hc ha).le (sq_nonneg (c - a))]
  have e : 3 + 2 * (a ^ 3 + b ^ 3 + c ^ 3) / (a * b * c) - (1 / a + 1 / b + 1 / c) = (3 * a * b * c + 2 * (a ^ 3 + b ^ 3 + c ^ 3) - (a * b + b * c + c * a)) / (a * b * c) := by
    first | (field_simp; ring) | field_simp
  have hnn : 0 ≤ (3 * a * b * c + 2 * (a ^ 3 + b ^ 3 + c ^ 3) - (a * b + b * c + c * a)) / (a * b * c) := div_nonneg (by linarith) habc.le
  linarith
