import OMAStatements.S_mse_706697
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_706697.main := by
  intro x hx h1
  have h1x : 0 < 1 - x := by linarith
  rw [lt_div_iff₀ (mul_pos (pow_pos hx 2) h1x)]
  nlinarith [mul_nonneg hx.le (sq_nonneg (x - 7 / 12)), mul_nonneg h1x.le (sq_nonneg (x - 7 / 12))]
