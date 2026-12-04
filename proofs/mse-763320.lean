import OMAStatements.S_mse_763320
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_763320.main := by
  have hnat : Nat.factorial 99 < 100 ^ 99 := lt_of_le_of_lt (Nat.factorial_le_pow 99) (pow_lt_pow_left₀ (by norm_num) (by norm_num) (by norm_num))
  have hA : (0 : ℝ) < (Nat.factorial 99 : ℝ) := by exact_mod_cast Nat.factorial_pos 99
  have hAlt : (Nat.factorial 99 : ℝ) < 100 ^ 99 := by exact_mod_cast hnat
  have h100 : (Nat.factorial 100 : ℝ) = 100 * (Nat.factorial 99 : ℝ) := by
    rw [show Nat.factorial 100 = 100 * Nat.factorial 99 from Nat.factorial_succ 99]
    push_cast <;> ring
  have e1 : ((Nat.factorial 99 : ℝ) ^ ((1 : ℝ) / 99)) ^ (9900 : ℕ) = (Nat.factorial 99 : ℝ) ^ (100 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hA.le]
    congr 1
    norm_num
  have e2 : ((100 * (Nat.factorial 99 : ℝ)) ^ ((1 : ℝ) / 100)) ^ (9900 : ℕ) = (100 * (Nat.factorial 99 : ℝ)) ^ (99 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1
    norm_num
  have key : (Nat.factorial 99 : ℝ) ^ (100 : ℕ) < (100 * (Nat.factorial 99 : ℝ)) ^ (99 : ℕ) := by
    rw [mul_pow]
    have h99 : (0 : ℝ) < (Nat.factorial 99 : ℝ) ^ 99 := pow_pos hA 99
    calc (Nat.factorial 99 : ℝ) ^ (100 : ℕ) = (Nat.factorial 99 : ℝ) ^ 99 * (Nat.factorial 99 : ℝ) := pow_succ _ 99
      _ < (Nat.factorial 99 : ℝ) ^ 99 * 100 ^ 99 := mul_lt_mul_of_pos_left hAlt h99
      _ = 100 ^ 99 * (Nat.factorial 99 : ℝ) ^ 99 := by ring
  rw [h100]
  apply lt_of_pow_lt_pow_left₀ 9900 (by positivity)
  rw [e1, e2]
  exact key
