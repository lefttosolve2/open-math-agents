import OMAStatements.S_mse_1166798
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1166798.main := by
  have h7 : ((Nat.factorial 7 : ℕ) : ℝ) = 5040 := by norm_num [Nat.factorial]
  have h8 : ((Nat.factorial 8 : ℕ) : ℝ) = 40320 := by norm_num [Nat.factorial]
  rw [h7, h8]
  have key : ((5040 : ℝ) ^ ((1 : ℝ) / 7)) ^ (56 : ℕ) < ((40320 : ℝ) ^ ((1 : ℝ) / 8)) ^ (56 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 5040), ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 40320)]
    rw [show (1 : ℝ) / 7 * ((56 : ℕ) : ℝ) = ((8 : ℕ) : ℝ) by norm_num, show (1 : ℝ) / 8 * ((56 : ℕ) : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
    norm_num
  exact lt_of_pow_lt_pow_left₀ 56 (by positivity) key
