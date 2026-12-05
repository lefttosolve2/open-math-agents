import OMAStatements.S_mse_1844773
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1844773.main := by
  intro a b c ha hb hc h
  have hac := add_pos ha hc
  have h2 : b * (a + c) = 2 * a * c := by
    field_simp at h
    linarith
  have p1 : 0 < 2 * a - b := by nlinarith [mul_pos ha ha]
  have p2 : 0 < 2 * c - b := by nlinarith [mul_pos hc hc]
  have hb2 : b ^ 2 ≤ a * c := by
    have e : (b * (a + c)) ^ 2 = (2 * a * c) ^ 2 := by rw [h2]
    by_contra hn
    push_neg at hn
    have := mul_lt_mul_of_pos_right hn (pow_pos hac 2)
    nlinarith [mul_nonneg (mul_pos ha hc).le (sq_nonneg (a - c))]
  rw [ge_iff_le, div_add_div _ _ p1.ne' p2.ne', le_div_iff₀ (mul_pos p1 p2)]
  nlinarith [hb2, h2]
