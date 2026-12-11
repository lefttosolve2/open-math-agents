import OMAStatements.S_mse_2454928
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2454928.main := by
  intro n
  constructor
  · intro h
    have h1 : n + 1 ∣ 1 := by
      have e : n ^ 3 + 2 = (n + 1) * (n ^ 2 - n + 1) + 1 := by ring
      rw [e] at h
      exact (dvd_add_right (dvd_mul_right _ _)).mp h
    rcases Int.isUnit_iff.mp (isUnit_of_dvd_one h1) with h2 | h2 <;> omega
  · rintro (rfl | rfl) <;> norm_num
