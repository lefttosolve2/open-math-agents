import OMAStatements.S_mse_627026
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_627026.main := by
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  replace hn : 1 ≤ n := hn
  induction n, hn using Nat.le_induction with
  | base =>
    rw [Finset.Icc_eq_empty (by norm_num)]
    norm_num
  | succ n hn ih =>
    have key := Nat.succ_mul_centralBinom_succ n
    rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at key
    have key' : ((n : ℚ) + 1) * (((2 * (n + 1)).choose (n + 1) : ℕ) : ℚ) = 2 * (2 * n + 1) * (((2 * n).choose n : ℕ) : ℚ) := by
      exact_mod_cast key
    have hC : (((2 * (n + 1)).choose (n + 1) : ℕ) : ℚ) = 2 * (2 * n + 1) * (((2 * n).choose n : ℕ) : ℚ) / ((n : ℚ) + 1) := by
      rw [eq_div_iff (by positivity)]
      linear_combination key'
    rw [Finset.prod_Icc_succ_top (by omega), ← ih, hC]
    push_cast
    ring
