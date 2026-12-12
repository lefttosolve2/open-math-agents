import OMAStatements.S_mse_104316
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_104316.main := by
  intro a b ha hb hp
  have hd : 2 ^ a - 1 ∣ 2 ^ (a * b) - 1 := by
    have := Nat.sub_dvd_pow_sub_pow (2 ^ a) 1 b
    rwa [one_pow, ← pow_mul] at this
  have h4 : 2 ^ 2 ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
  have hab : a < a * b := by nlinarith
  have hlt : 2 ^ a < 2 ^ (a * b) := Nat.pow_lt_pow_right (by norm_num) hab
  rcases hp.eq_one_or_self_of_dvd _ hd with h | h <;> omega
