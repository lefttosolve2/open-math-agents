import OMAStatements.S_mse_1896243
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1896243.main := by
  intro p
  constructor
  · rintro ⟨hp, hp2, hp4⟩
    have := hp.two_le
    have h3 : 3 ∣ p ∨ 3 ∣ p + 2 ∨ 3 ∣ p + 4 := by omega
    rcases h3 with h | h | h
    · exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm
    · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp2).mp h
      omega
    · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp4).mp h
      omega
  · rintro rfl
    norm_num
