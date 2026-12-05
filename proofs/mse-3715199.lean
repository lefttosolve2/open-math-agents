import OMAStatements.S_mse_3715199
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3715199.main := by
  intro a b c ha hb hc
  have hP : 0 < (a + b) * (b + c) * (c + a) := by positivity
  have e : a ^ 3 / ((a + b) * (a + c)) + b ^ 3 / ((b + c) * (b + a)) + c ^ 3 / ((c + a) * (c + b)) =
      (a ^ 3 * (b + c) + b ^ 3 * (c + a) + c ^ 3 * (a + b)) / ((a + b) * (b + c) * (c + a)) := by
    field_simp
    ring
  have key : (a + b + c) * ((a + b) * (b + c) * (c + a)) ≤ 4 * (a ^ 3 * (b + c) + b ^ 3 * (c + a) + c ^ 3 * (a + b)) := by
    nlinarith [mul_nonneg (mul_nonneg ha.le hb.le) (sq_nonneg (a - b)), mul_nonneg (mul_nonneg hb.le hc.le) (sq_nonneg (b - c)),
      mul_nonneg (mul_nonneg ha.le hc.le) (sq_nonneg (a - c)), sq_nonneg (a * b - b * c), sq_nonneg (b * c - c * a),
      sq_nonneg (a * b - c * a)]
  rw [e, ge_iff_le, div_le_div_iff₀ (by norm_num) hP]
  linarith
