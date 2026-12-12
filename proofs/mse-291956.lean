import OMAStatements.S_mse_291956
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_291956.main := by
  intro p hp h5
  have h2 : ¬ 2 ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h
    omega
  have h5' : ¬ 5 ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp h
    omega
  omega
