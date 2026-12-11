import OMAReductions.R_TernaryGoldbachConjecture_ternaryGoldbach_R1_H3_R1
import Mathlib

theorem OMA.solution : OMA.R_TernaryGoldbachConjecture_ternaryGoldbach_R1_H3_R1.H1 := by
  intro x hlo hhi
  obtain ⟨p, hp, hgt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (x / 2) (by omega)
  exact ⟨p, hp, by omega, by omega⟩
