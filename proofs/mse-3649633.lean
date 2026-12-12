import OMAStatements.S_mse_3649633
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3649633.main := by
  intro x hx
  have h0 : 0 < x := by linarith
  have hx0 : x ≠ 0 := h0.ne'
  have hx1 : x + 1 ≠ 0 := (by linarith : (0:ℝ) < x + 1).ne'
  have e : 1 / x ^ 3 - 1 / (x + 1) ^ 3 - 1 / x ^ 4 = (2 * x ^ 3 - 2 * x - 1) / (x ^ 4 * (x + 1) ^ 3) := by
    first | (field_simp; ring) | field_simp
  have hp : 0 < (2 * x ^ 3 - 2 * x - 1) / (x ^ 4 * (x + 1) ^ 3) := by
    apply div_pos
    · nlinarith [mul_nonneg (mul_nonneg h0.le h0.le) (sub_nonneg.2 hx), mul_nonneg h0.le (sub_nonneg.2 hx)]
    · positivity
  linarith
