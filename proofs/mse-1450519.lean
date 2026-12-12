import OMAStatements.S_mse_1450519
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1450519.main := by
  intro a b c h hg
  have h1 : Nat.gcd a b ∣ a := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd a b ∣ b := Nat.gcd_dvd_right _ _
  have h3 : Nat.gcd a b ∣ b + c := h1.trans h
  have h4 : Nat.gcd a b ∣ c := (Nat.dvd_add_right h2).1 h3
  have h5 := Nat.dvd_gcd h2 h4
  rw [hg] at h5
  exact Nat.dvd_one.1 h5
