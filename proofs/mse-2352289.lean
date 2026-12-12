import OMAStatements.S_mse_2352289
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2352289.main := by
  intro m n h
  have e : m + n ^ 3 = (m + n ^ 2) + n * ((m + n ^ 2) - (m + n)) := by ring
  rw [e]
  exact dvd_add h (dvd_mul_of_dvd_right (dvd_sub h dvd_rfl) n)
