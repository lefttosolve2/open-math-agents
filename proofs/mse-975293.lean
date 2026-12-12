import OMAStatements.S_mse_975293
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_975293.main := by
  refine ⟨⟨6, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩, ?_⟩
  rintro p ⟨x, y, hx, hy, hxy, rfl⟩
  obtain rfl : y = 10 - x := by linarith
  have hg : 0 < x ^ 2 * (10 - x) + 2 * x * (10 - x) + 12 * x + 96 := by
    have h1 := mul_pos (mul_pos hx hx) hy
    have h2 := mul_pos hx hy
    nlinarith
  nlinarith [mul_nonneg (sq_nonneg (x - 6)) hg.le]
