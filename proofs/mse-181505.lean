import OMAStatements.S_mse_181505
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_181505.main := by
  intro a b ha hb hp
  have hd : Nat.gcd a b ∣ a + b := Nat.dvd_add (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)
  have hle := Nat.le_of_dvd ha (Nat.gcd_dvd_left a b)
  rcases hp.eq_one_or_self_of_dvd _ hd with h | h
  · exact h
  · omega
