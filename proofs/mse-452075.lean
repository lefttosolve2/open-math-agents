import OMAStatements.S_mse_452075
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_452075.main := by
  rintro n hn ⟨h1, h2⟩
  have h3 : ¬ 3 ∣ 2 ^ n := fun h => by
    have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h
    norm_num at this
  rcases Nat.lt_or_ge n 3 with hlt | hge3
  · interval_cases n
    · exact absurd h1 Nat.not_prime_zero
    · exact absurd h1 Nat.not_prime_one
    · exact absurd rfl hn
  · have h8 : 8 ≤ 2 ^ n := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hge3
    have hm : 3 ∣ 2 ^ n - 1 ∨ 3 ∣ 2 ^ n + 1 := by omega
    rcases hm with h | h
    · rcases h1.eq_one_or_self_of_dvd 3 h with h' | h' <;> omega
    · rcases h2.eq_one_or_self_of_dvd 3 h with h' | h' <;> omega
