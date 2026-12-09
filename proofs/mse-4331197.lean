import OMAStatements.S_mse_4331197
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4331197.main := by
  intro r x hr hr1 hx hxr
  have hd : 0 < 1 - x * r := by nlinarith [mul_le_mul_of_nonneg_left hr1.le hx]
  have h1 : 0 ≤ 1 - r ^ 2 := by nlinarith
  rw [abs_of_nonneg (div_nonneg (by linarith) hd.le), div_le_iff₀ hd]
  nlinarith [mul_nonneg hx h1]
