import OMAStatements.S_mse_4304623
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4304623.main := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h := Nat.succ_mul_centralBinom_succ n
    rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at h
    have h' : ((n : ℚ) + 1) * ((2 * (n + 1)).choose (n + 1) : ℚ) = 2 * (2 * n + 1) * ((2 * n).choose n : ℚ) := by exact_mod_cast h
    push_cast
    rw [pow_succ]
    have h4 : (0 : ℚ) < 4 ^ n := by positivity
    rw [div_add_div _ _ h4.ne' (by positivity), div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (-8 * (4 : ℚ) ^ n * 4 ^ n) * h'
