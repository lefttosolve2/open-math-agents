import OMAStatements.S_mse_1274180
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1274180.main := by
  intro x h0 h6 h12 h18 h24
  have h5 : 5 ∣ x ∨ 5 ∣ x + 6 ∨ 5 ∣ x + 12 ∨ 5 ∣ x + 18 ∨ 5 ∣ x + 24 := by omega
  rcases h5 with h | h | h | h | h
  · exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_five h0).mp h).symm
  · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five h6).mp h
    omega
  · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five h12).mp h
    omega
  · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five h18).mp h
    omega
  · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five h24).mp h
    omega
