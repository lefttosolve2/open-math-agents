import OMAStatements.S_mse_1131934
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1131934.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have e1 : (m + 2) ^ 2 - 1 = (m + 1) * (m + 3) := by
    have e : (m + 2) ^ 2 = (m + 1) * (m + 3) + 1 := by ring
    omega
  rw [e1]
  constructor
  · intro h
    have h1 : m + 1 ∣ (m + 2) ^ 3 + 1 := dvd_trans (dvd_mul_right _ _) h
    have e2 : (m + 2) ^ 3 + 1 = (m + 1) * (m ^ 2 + 5 * m + 7) + 2 := by ring
    rw [e2] at h1
    have h2 : m + 1 ∣ 2 := (Nat.dvd_add_right (dvd_mul_right _ _)).mp h1
    have h3 : m + 1 ≤ 2 := Nat.le_of_dvd (by norm_num) h2
    have hm1 : m ≤ 1 := by omega
    interval_cases m
    · rfl
    · revert h
      decide
  · intro h
    obtain rfl : m = 0 := by omega
    decide
