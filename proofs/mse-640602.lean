import OMAStatements.S_mse_640602
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_640602.main := by
  have key : ∀ n : ℕ, 2 ≤ n → (n + 1) ^ n ≤ (n + 1) * n ^ n := by
    intro n hn
    have hpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hn0 : (n : ℝ) ≠ 0 := hpos.ne'
    have h1 : 1 + 1 / (n : ℝ) ≤ Real.exp (1 / (n : ℝ)) := by linarith [Real.add_one_le_exp (1 / (n : ℝ))]
    have h2 : (1 + 1 / (n : ℝ)) ^ n ≤ Real.exp 1 := by
      calc (1 + 1 / (n : ℝ)) ^ n ≤ (Real.exp (1 / (n : ℝ))) ^ n := by gcongr
        _ = Real.exp 1 := by rw [← Real.exp_nat_mul, mul_one_div_cancel hn0]
    have h3 := Real.exp_one_lt_d9
    have e2 : ((n : ℝ) + 1) ^ n = (n : ℝ) ^ n * (1 + 1 / (n : ℝ)) ^ n := by
      rw [← mul_pow, mul_add, mul_one, mul_one_div_cancel hn0]
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hp : (0 : ℝ) < (n : ℝ) ^ n := by positivity
    have hR : ((n : ℝ) + 1) ^ n ≤ ((n : ℝ) + 1) * (n : ℝ) ^ n := by
      rw [e2, mul_comm ((n : ℝ) + 1)]
      exact mul_le_mul_of_nonneg_left (by linarith) hp.le
    exact_mod_cast hR
  intro n hn
  have h3 : 3 ≤ n := hn
  clear hn
  induction n, h3 using Nat.le_induction with
  | base => norm_num [Nat.factorial]
  | succ k hk ih =>
    rw [Nat.factorial_succ, mul_pow]
    have kk := key k (by omega)
    calc (k + 1) ^ (k + 1) = (k + 1) ^ k * (k + 1) := pow_succ _ _
      _ ≤ (k + 1) * k ^ k * (k + 1) := Nat.mul_le_mul_right _ kk
      _ = (k + 1) ^ 2 * k ^ k := by ring
      _ < (k + 1) ^ 2 * (Nat.factorial k) ^ 2 := Nat.mul_lt_mul_of_pos_left ih (by positivity)
