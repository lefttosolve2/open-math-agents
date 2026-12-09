import OMAStatements.S_mse_1507393
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1507393.main := by
  intro n hn h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have e : (m + 1) ^ 2 = (m + 1 + 1) * m + 1 := by ring
  rw [e] at h
  have h1 : m + 1 + 1 ∣ 1 := (Nat.dvd_add_right (dvd_mul_right _ _)).mp h
  have h2 := Nat.le_of_dvd one_pos h1
  omega
