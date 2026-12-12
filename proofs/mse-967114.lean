import OMAStatements.S_mse_967114
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_967114.main := by
  intro p hp h5
  have h2 : ¬ 2 ∣ p := fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd
    omega
  have h3 : ¬ 3 ∣ p := fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd
    omega
  omega
