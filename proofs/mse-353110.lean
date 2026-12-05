import OMAStatements.S_mse_353110
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_353110.main := by
  intro n A h27 h64
  calc A = A * (A ^ 64) ^ 8 := by rw [h64, one_pow, mul_one]
    _ = A ^ 513 := by rw [← pow_mul, ← pow_succ'] <;> norm_num
    _ = (A ^ 27) ^ 19 := by rw [show 513 = 27 * 19 by norm_num, pow_mul]
    _ = 1 := by rw [h27, one_pow]
