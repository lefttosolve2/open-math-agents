import OMAStatements.S_mse_634443
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_634443.main := by
  intro p q r hp hq hr h1 h2
  have hr' : r = 2 * q + 1 := by omega
  have h3 : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 := by omega
  rcases h3 with h | h | h
  · have hd : 3 ∣ q := Nat.dvd_of_mod_eq_zero h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hd
    omega
  · have hd : 3 ∣ r := by omega
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hr).mp hd
    have hq1 : q = 1 := by omega
    rw [hq1] at hq
    exact absurd hq Nat.not_prime_one
  · have hd : 3 ∣ p := by omega
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd
    omega
