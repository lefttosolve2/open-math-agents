import OMAStatements.S_mse_1456401
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1456401.main := by
  intro n h
  have hd : 41 ∣ 42 ^ n - 1 := by simpa using Nat.sub_one_dvd_pow_sub_one 42 n
  have h41 : 41 = 42 ^ n - 1 := (Nat.prime_dvd_prime_iff_eq (by norm_num) h).mp hd
  have h42 : 42 ^ n = 42 ^ 1 := by
    have : 1 ≤ 42 ^ n := Nat.one_le_pow _ _ (by norm_num)
    omega
  have hn : n = 1 := Nat.pow_right_injective (by norm_num) h42
  rw [hn]
  exact odd_one
