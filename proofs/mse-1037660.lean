import OMAStatements.S_mse_1037660
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1037660.main := by
  intro p q a hp hq h hc
  have h1 : p ∣ a * q := hp.dvd_of_dvd_pow h
  rcases (Nat.Prime.dvd_mul hp).mp h1 with h2 | h2
  · exfalso
    have h3 : p ∣ Nat.gcd a p := Nat.dvd_gcd h2 dvd_rfl
    rw [Nat.Coprime.gcd_eq_one hc] at h3
    exact hp.one_lt.ne' (Nat.dvd_one.mp h3)
  · exact (Nat.prime_dvd_prime_iff_eq hp hq).mp h2
