import OMAStatements.S_mse_265950
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_265950.main := by
  intro p
  constructor
  · rintro ⟨h0, h2, h6, h8, h12, h14⟩
    have := h0.two_le
    have h5 : 5 ∣ p ∨ 5 ∣ p + 2 ∨ 5 ∣ p + 6 ∨ 5 ∣ p + 8 ∨ 5 ∣ p + 14 := by omega
    rcases h5 with h | h | h | h | h
    · exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_five h0).mp h).symm
    · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five h2).mp h
      have hp3 : p = 3 := by omega
      subst hp3
      norm_num at h6
    · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five h6).mp h
      omega
    · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five h8).mp h
      omega
    · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five h14).mp h
      omega
  · rintro rfl
    norm_num
