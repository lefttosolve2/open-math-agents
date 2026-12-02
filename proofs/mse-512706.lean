import OMAStatements.S_mse_512706
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_512706.main := by
  intro N
  refine ⟨2 ^ (N + 1), ?_, ?_⟩
  · calc N < N + 1 := by omega
      _ < 2 ^ (N + 1) := Nat.lt_two_pow_self
  · rw [Nat.totient_prime_pow_succ Nat.prime_two N]
    intro h
    have h3 : 3 ∣ 2 ^ N := by simpa using h
    have := Nat.prime_three.dvd_of_dvd_pow h3
    omega
