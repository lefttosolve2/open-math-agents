import OMAStatements.S_mse_502571
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_502571.main := by
  intro a b
  constructor
  · intro h
    have ha : a ∣ Nat.gcd a b := by rw [h]; exact Nat.dvd_lcm_left a b
    have hb : b ∣ Nat.gcd a b := by rw [h]; exact Nat.dvd_lcm_right a b
    have h1 : a = Nat.gcd a b := Nat.dvd_antisymm ha (Nat.gcd_dvd_left a b)
    have h2 : b = Nat.gcd a b := Nat.dvd_antisymm hb (Nat.gcd_dvd_right a b)
    omega
  · rintro rfl
    simp
