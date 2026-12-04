import OMAStatements.S_mse_4024960
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4024960.main := by
  constructor
  · exact ⟨2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · rintro v ⟨x, y, hx, hy, h, rfl⟩
    have h1 : 3 * x / 4 + 3 / x - 3 = 3 * (x - 2) ^ 2 / (4 * x) := by
      field_simp
      ring
    have h2 : y / 2 + 9 / (2 * y) - 3 = (y - 3) ^ 2 / (2 * y) := by
      field_simp
      ring
    have h3 : 0 ≤ 3 * (x - 2) ^ 2 / (4 * x) := div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by linarith)
    have h4 : 0 ≤ (y - 3) ^ 2 / (2 * y) := div_nonneg (sq_nonneg _) (by linarith)
    linarith
