import OMAStatements.S_mse_3536371
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3536371.main := by
  intro n
  have e : 16 * (n ^ 2 - n - 1) ^ 2 = (2 * n - 1) * ((2 * n - 1) ^ 3 - 10 * (2 * n - 1)) + 25 := by ring
  rw [e, dvd_add_right (dvd_mul_right _ _)]
  constructor
  · intro h
    have ha : |2 * n - 1| ≤ 25 := Int.le_of_dvd (by norm_num) ((abs_dvd _ _).mpr h)
    rw [abs_le] at ha
    have hl : -12 ≤ n := by omega
    have hu : n ≤ 13 := by omega
    clear ha e
    interval_cases n <;> revert h <;> decide
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> decide
