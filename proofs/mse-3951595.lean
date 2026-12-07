import OMAStatements.S_mse_3951595
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3951595.main := by
  intro x y hxy
  show x + 1 / (x ^ 2 + 1) < y + 1 / (y ^ 2 + 1)
  have hx : x ^ 2 + 1 ≠ 0 := by positivity
  have hy : y ^ 2 + 1 ≠ 0 := by positivity
  have key : 1 / (x ^ 2 + 1) - 1 / (y ^ 2 + 1) = (y - x) * (x + y) / ((x ^ 2 + 1) * (y ^ 2 + 1)) := by
    first | (field_simp; ring) | field_simp
  have hP : 0 < (x ^ 2 + 1) * (y ^ 2 + 1) - x - y := by
    nlinarith [sq_nonneg (x - 1 / 2), sq_nonneg (y - 1 / 2), sq_nonneg (x * y)]
  have hlt : (y - x) * (x + y) / ((x ^ 2 + 1) * (y ^ 2 + 1)) < y - x := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos (sub_pos.mpr hxy) hP]
  linarith
