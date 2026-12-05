import OMAStatements.S_mse_3240319
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3240319.main := by
  intro p a b hp ha hb h hap
  rcases (Nat.Prime.dvd_mul hp).mp h with h1 | h1
  · exact absurd (Nat.le_of_dvd ha h1) (by omega)
  · exact Nat.le_of_dvd hb h1
