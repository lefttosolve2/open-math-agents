import OMAStatements.S_mo_339085
import Mathlib

open OMA.S_mo_339085


theorem OMA.solution : type_of% @OMA.S_mo_339085.main := by
  intro r t M T z h1 h2
  have hd : T ∣ M ^ 2 - 4 * r * t := by
    have : M ^ 2 - 4 * r * t = (M + 2 * z) * (M - 2 * z) + 4 * (z ^ 2 - r * t) := by ring
    rw [this]
    exact dvd_add (dvd_mul_of_dvd_left h2 _) (dvd_mul_of_dvd_right h1 _)
  exact ⟨hd, fun hne => Int.natAbs_le_of_dvd_ne_zero hd hne⟩
