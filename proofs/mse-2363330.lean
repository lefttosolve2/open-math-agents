import OMAStatements.S_mse_2363330
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2363330.main := by
  intro a b c ha hb hc h hp
  rcases (Nat.Prime.dvd_mul hp).mp h with h1 | h1
  · rcases (Nat.Prime.dvd_mul hp).mp h1 with h2 | h2
    · have := Nat.le_of_dvd ha h2
      omega
    · have := Nat.le_of_dvd hb h2
      omega
  · have := Nat.le_of_dvd hc h1
    omega
