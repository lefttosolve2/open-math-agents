import OMAStatements.S_mse_2115198
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2115198.main := by
  intro a b c k ha hb hc h1 h2 h3 hk
  have hc2 : 0 < c ^ 2 := by positivity
  have hsq : c ^ 2 < (a + b) ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr h3) (by positivity : (0 : ℝ) < a + b + c)]
  have hqm : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
  by_contra hcon
  have := mul_le_mul_of_nonneg_right (not_lt.mp hcon) hc2.le
  linarith
