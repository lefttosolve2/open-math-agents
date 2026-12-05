import OMAStatements.S_mse_1233153
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1233153.main := by
  intro a b c ha hb hc h
  have ha' := ha.ne'
  have hb' := hb.ne'
  have hc' := hc.ne'
  have habc : 0 < a * b * c := by positivity
  have key : 0 ≤ 2 * (a ^ 3 + b ^ 3 + c ^ 3) + 3 * (a * b * c) - (a * b + b * c + c * a) * (a + b + c) := by
    nlinarith [mul_nonneg (add_pos ha hb).le (sq_nonneg (a - b)), mul_nonneg (add_pos hb hc).le (sq_nonneg (b - c)), mul_nonneg (add_pos ha hc).le (sq_nonneg (a - c))]
  have e : 2 * (a ^ 3 + b ^ 3 + c ^ 3) / (a * b * c) + 3 - (1 / a + 1 / b + 1 / c) = (2 * (a ^ 3 + b ^ 3 + c ^ 3) + 3 * (a * b * c) - (a * b + b * c + c * a) * (a + b + c)) / (a * b * c) := by
    rw [h]
    field_simp
    ring
  have h2 : 0 ≤ 2 * (a ^ 3 + b ^ 3 + c ^ 3) / (a * b * c) + 3 - (1 / a + 1 / b + 1 / c) := by
    rw [e]
    exact div_nonneg key habc.le
  linarith
