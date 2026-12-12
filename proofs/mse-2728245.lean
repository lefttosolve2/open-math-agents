import OMAStatements.S_mse_2728245
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2728245.main := by
  intro n
  constructor
  · intro h
    by_contra h3
    have hc : Nat.Coprime 3 n := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3
    rw [Nat.totient_mul hc, Nat.totient_prime Nat.prime_three] at h
    have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact h3 (dvd_zero 3))
    have := Nat.totient_pos.mpr hn
    omega
  · intro h
    exact Nat.totient_mul_of_prime_of_dvd Nat.prime_three h
