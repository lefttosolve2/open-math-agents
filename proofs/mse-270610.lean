import OMAStatements.S_mse_270610
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_270610.main := by
  rintro a b c ⟨ha0, ha1⟩ ⟨hb0, hb1⟩ ⟨hc0, hc1⟩
  have u1 : 0 ≤ 1 - a := by linarith
  have u2 : 0 ≤ 1 - b := by linarith
  have u3 : 0 ≤ 1 - c := by linarith
  nlinarith [mul_nonneg (mul_nonneg u1 u2) u3, mul_nonneg (mul_nonneg ha0 hb0) hc0, mul_nonneg (mul_nonneg ha0 u1) u2, mul_nonneg (mul_nonneg hb0 u2) u3, mul_nonneg (mul_nonneg hc0 u3) u1]
