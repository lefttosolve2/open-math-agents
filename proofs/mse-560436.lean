import OMAStatements.S_mse_560436
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_560436.main := by
  have e1 : (((Nat.factorial 7 : ℕ) : ℝ) ^ (1 / 7 : ℝ)) ^ (56 : ℕ) = ((Nat.factorial 7 : ℕ) : ℝ) ^ (8 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast]
    norm_num
  have e2 : (((Nat.factorial 8 : ℕ) : ℝ) ^ (1 / 8 : ℝ)) ^ (56 : ℕ) = ((Nat.factorial 8 : ℕ) : ℝ) ^ (7 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast]
    norm_num
  have key : ((Nat.factorial 7 : ℕ) : ℝ) ^ (8 : ℕ) < ((Nat.factorial 8 : ℕ) : ℝ) ^ (7 : ℕ) := by
    rw [show Nat.factorial 7 = 5040 by rfl, show Nat.factorial 8 = 40320 by rfl]
    norm_num
  have h56 : (((Nat.factorial 7 : ℕ) : ℝ) ^ (1 / 7 : ℝ)) ^ (56 : ℕ) < (((Nat.factorial 8 : ℕ) : ℝ) ^ (1 / 8 : ℝ)) ^ (56 : ℕ) := by
    rw [e1, e2]
    exact key
  exact lt_of_pow_lt_pow_left₀ 56 (by positivity) h56
