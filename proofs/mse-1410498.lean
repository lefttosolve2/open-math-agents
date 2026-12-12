import OMAStatements.S_mse_1410498
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1410498.main := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num [Nat.factorial]
  | succ m hm ih =>
    have hm0 : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have key : ((m:ℝ) + 1) ^ m ≤ Real.exp 1 * (m:ℝ) ^ m := by
      have h1 : (m:ℝ) + 1 ≤ m * Real.exp (1 / m) := by
        have h := Real.add_one_le_exp (1 / (m:ℝ))
        calc (m:ℝ) + 1 = m * (1 / m + 1) := by rw [mul_add, mul_one_div_cancel hm0.ne', mul_one, add_comm]
          _ ≤ m * Real.exp (1 / m) := mul_le_mul_of_nonneg_left h hm0.le
      calc ((m:ℝ) + 1) ^ m ≤ (m * Real.exp (1 / m)) ^ m := pow_le_pow_left₀ (by positivity) h1 m
        _ = Real.exp 1 * (m:ℝ) ^ m := by
          rw [mul_pow, ← Real.exp_nat_mul, mul_one_div_cancel hm0.ne']
          ring
    have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have k2 : ((m:ℝ) + 1) ^ m < 3 * (m:ℝ) ^ m := lt_of_le_of_lt key (mul_lt_mul_of_pos_right he (pow_pos hm0 m))
    rw [div_lt_iff₀ (by positivity)] at ih
    rw [Nat.factorial_succ]
    push_cast
    rw [div_lt_iff₀ (by positivity)]
    have hf : (0:ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
    calc ((m:ℝ) + 1) ^ (m + 1) = ((m:ℝ) + 1) * ((m:ℝ) + 1) ^ m := by ring
      _ < ((m:ℝ) + 1) * (3 * (m:ℝ) ^ m) := mul_lt_mul_of_pos_left k2 (by positivity)
      _ < ((m:ℝ) + 1) * (3 * ((m.factorial : ℝ) * 3 ^ m)) := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left ih (by norm_num)) (by positivity)
      _ = ((m:ℝ) + 1) * (m.factorial : ℝ) * 3 ^ (m + 1) := by ring
