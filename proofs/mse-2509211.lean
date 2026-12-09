import OMAStatements.S_mse_2509211
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2509211.main := by
  intro n hn hp
  have hd : 10 ^ n + 1 ∣ 10 ^ (3 * n) + 1 := by
    have := Odd.nat_add_dvd_pow_add_pow (10 ^ n) 1 (by decide : Odd 3)
    rw [show 3 * n = n * 3 by ring, pow_mul]
    simpa using this
  have h10 : 1 ≤ 10 ^ n := Nat.one_le_pow _ _ (by norm_num)
  rcases hp.eq_one_or_self_of_dvd _ hd with h | h
  · omega
  · have h' : 10 ^ n = 10 ^ (3 * n) := by omega
    have := Nat.pow_right_injective (by norm_num : 2 ≤ 10) h'
    omega
