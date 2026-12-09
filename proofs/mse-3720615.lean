import OMAStatements.S_mse_3720615
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3720615.main := by
  intro n _ x h0 h1
  have a : 0 ≤ (1 - x) ^ n := pow_nonneg (by linarith) n
  have b : 1 + (n : ℝ) * x ≤ (1 + x) ^ n := one_add_mul_le_pow (by linarith) n
  have c : ((1 - x) * (1 + x)) ^ n ≤ 1 := pow_le_one₀ (by nlinarith) (by nlinarith)
  rw [mul_pow] at c
  have d : (1 - x) ^ n * (1 + (n : ℝ) * x) ≤ 1 := le_trans (mul_le_mul_of_nonneg_left b a) c
  have e : 0 ≤ (n : ℝ) * x * (1 - x) ^ n := mul_nonneg (mul_nonneg (Nat.cast_nonneg n) h0) a
  rw [abs_of_nonneg e]
  nlinarith
