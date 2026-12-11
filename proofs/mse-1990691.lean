import OMAStatements.S_mse_1990691
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1990691.main := by
  intro G H _ _ _ _ hcop φ g
  have h1 : orderOf (φ g) ∣ Nat.card G := (orderOf_map_dvd φ g).trans (orderOf_dvd_natCard g)
  have h2 : orderOf (φ g) ∣ Nat.card H := orderOf_dvd_natCard (φ g)
  have h3 := Nat.dvd_gcd h1 h2
  rw [Nat.Coprime.gcd_eq_one hcop] at h3
  exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp h3)
