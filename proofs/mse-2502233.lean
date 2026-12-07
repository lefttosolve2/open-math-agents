import OMAStatements.S_mse_2502233
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2502233.main := by
  intro a b
  have h1 := abs_add_le (a + b) (a - b)
  rw [show a + b + (a - b) = 2 * a by ring, abs_mul, abs_two] at h1
  have h2 := abs_add_le (a + b) (b - a)
  rw [show a + b + (b - a) = 2 * b by ring, abs_mul, abs_two, abs_sub_comm b a] at h2
  linarith
