import OMAStatements.S_mse_2429512
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2429512.main := by
  intro a b c ha hb hc h
  have hpos : 0 < a + b + c := by linarith
  have hS : 0 ≤ 1 / a + 1 / b + 1 / c := by positivity
  have hx : 1 / a * (1 / b) + 1 / b * (1 / c) + 1 / c * (1 / a) = (a + b + c) * (1 / (a * b * c)) := by
    field_simp <;> ring
  have h3 : 3 / (a * b * c) = 3 * (1 / (a * b * c)) := by ring
  rw [h3] at h
  have m := mul_le_mul_of_nonneg_left h hpos.le
  have key : (a + b + c) ^ 2 ≤ (1 / a + 1 / b + 1 / c) ^ 2 := by
    nlinarith [sq_nonneg (1 / a - 1 / b), sq_nonneg (1 / b - 1 / c), sq_nonneg (1 / c - 1 / a), hx, m]
  nlinarith [key, add_pos_of_nonneg_of_pos hS hpos]
