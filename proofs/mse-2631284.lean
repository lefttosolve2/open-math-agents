import OMAStatements.S_mse_2631284
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2631284.main := by
  intro n
  constructor
  · intro h
    have h9 : n + 2 ∣ 9 := by
      have e : n ^ 2 + 5 + 4 * (n + 2) = (n + 2) * (n + 2) + 9 := by ring
      have h2 : n + 2 ∣ n ^ 2 + 5 + 4 * (n + 2) := dvd_add h (dvd_mul_left _ _)
      rw [e] at h2
      exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp h2
    have hle : n + 2 ≤ 9 := Nat.le_of_dvd (by norm_num) h9
    have hn7 : n ≤ 7 := by omega
    interval_cases n <;> revert h9 <;> decide
  · rintro (rfl | rfl) <;> decide
