import OMAStatements.S_mse_78746
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_78746.main := by
  intro p hp h
  have h2 : ¬ 2 ∣ p := fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd
    omega
  omega
