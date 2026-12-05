import OMAStatements.S_mse_804846
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_804846.main := by
  intro n
  constructor
  · intro h
    rcases n with _ | m
    · left
      rfl
    · right
      have e : (m + 1) ^ 2 + 1 = (m + 1 + 1) * m + 2 := by ring
      rw [e] at h
      have h2 : m + 1 + 1 ∣ 2 := (Nat.dvd_add_right (dvd_mul_right _ _)).mp h
      have := Nat.le_of_dvd (by norm_num) h2
      omega
  · rintro (rfl | rfl) <;> norm_num
