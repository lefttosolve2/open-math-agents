import OMAStatements.S_mse_2909238
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2909238.main := by
  intro a b
  constructor
  · intro h
    apply Nat.Coprime.mul_right
    · exact Nat.coprime_self_add_left.mpr (Nat.Coprime.symm h)
    · exact Nat.coprime_add_self_left.mpr h
  · intro h
    have h1 : Nat.gcd a b ∣ Nat.gcd (a + b) (a * b) := Nat.dvd_gcd (dvd_add (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)) (dvd_mul_of_dvd_left (Nat.gcd_dvd_left a b) b)
    rw [h] at h1
    exact Nat.dvd_one.mp h1
