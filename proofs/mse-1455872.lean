import OMAStatements.S_mse_1455872
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1455872.main := by
  intro m h0 h2 h4
  have h3 : 3 ∣ m ∨ 3 ∣ m + 2 ∨ 3 ∣ m + 4 := by omega
  rcases h3 with h | h | h
  · exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_three h0).mp h).symm
  · have h5 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h2).mp h
    have hm : m = 1 := by omega
    rw [hm] at h0
    exact absurd h0 Nat.not_prime_one
  · have h5 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h4).mp h
    omega
