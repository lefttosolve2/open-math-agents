import OMAStatements.S_mse_2751864
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2751864.main := by
  intro n hn
  constructor
  · intro h
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have e : (m + 1) ^ 2 + 1 = (m + 1 + 1) * m + 2 := by ring
    rw [e] at h
    have h2 : m + 1 + 1 ∣ 2 := (Nat.dvd_add_right (dvd_mul_right _ _)).mp h
    have := Nat.le_of_dvd (by norm_num) h2
    omega
  · rintro rfl
    norm_num
