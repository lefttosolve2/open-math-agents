import OMAStatements.S_mse_362932
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_362932.main := by
  intro h
  rw [Nat.perfect_iff_sum_divisors_eq_two_mul (by norm_num)] at h
  have hp13 : Nat.Prime 13 := by norm_num
  have hp : Nat.Prime 2659 := by norm_num
  have hcop : Nat.Coprime (13 ^ 2) (2659 ^ 2) := by norm_num
  rw [show (34567 : ℕ) ^ 2 = 13 ^ 2 * 2659 ^ 2 by norm_num, Nat.Coprime.sum_divisors_mul hcop,
    Nat.sum_divisors_prime_pow (k := 2) hp13, Nat.sum_divisors_prime_pow (k := 2) hp] at h
  norm_num [Finset.sum_range_succ] at h
