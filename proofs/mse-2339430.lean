import OMAStatements.S_mse_2339430
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2339430.main := by
  intro p a b hp _ ha hab hb h
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hd : (p : ℤ) ∣ (b - a) * (b + a) := by
    have := Int.modEq_iff_dvd.mp h
    have e : (b - a) * (b + a) = b ^ 2 - a ^ 2 := by ring
    rw [e]
    exact this
  have hb2 : 2 * b ≤ (p : ℤ) - 1 := by omega
  rcases hpz.dvd_or_dvd hd with h1 | h1
  · have := Int.le_of_dvd (by omega) h1
    omega
  · have := Int.le_of_dvd (by omega) h1
    omega
