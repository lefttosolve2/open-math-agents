import OMAStatements.S_mse_1458173
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1458173.main := by
  intro a b c _ _ hbc h
  constructor
  · have g1 : Nat.gcd a b ∣ b := Nat.gcd_dvd_right a b
    have g2 : Nat.gcd a b ∣ b + c := (Nat.gcd_dvd_left a b).trans h
    have g3 : Nat.gcd a b ∣ c := (Nat.dvd_add_right g1).mp g2
    have g4 := Nat.dvd_gcd g1 g3
    rw [hbc] at g4
    exact Nat.dvd_one.mp g4
  · have g1 : Nat.gcd a c ∣ c := Nat.gcd_dvd_right a c
    have g2 : Nat.gcd a c ∣ b + c := (Nat.gcd_dvd_left a c).trans h
    have g3 : Nat.gcd a c ∣ b := (Nat.dvd_add_left g1).mp g2
    have g4 := Nat.dvd_gcd g3 g1
    rw [hbc] at g4
    exact Nat.dvd_one.mp g4
