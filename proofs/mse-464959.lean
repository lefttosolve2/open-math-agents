import OMAStatements.S_mse_464959
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_464959.main := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    have he := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
    have h2 : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num [Nat.factorial]
    have hc : (((2 : ℕ).choose 2 : ℕ) : ℝ) = 1 := by norm_num
    rw [h2, hc]
    linarith
  | succ n hn ih =>
    have hc : (((n + 1).choose 2 : ℕ) : ℝ) = ((n.choose 2 : ℕ) : ℝ) + n := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
      push_cast
      ring
    rw [hc, Real.exp_add, Nat.factorial_succ]
    push_cast
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have he := Real.add_one_lt_exp hn0
    have hf : (0 : ℝ) ≤ (n.factorial : ℝ) := by positivity
    have hm := mul_lt_mul'' he ih (by positivity) hf
    nlinarith [hm]
