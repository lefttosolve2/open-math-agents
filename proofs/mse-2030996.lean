import OMAStatements.S_mse_2030996
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2030996.main := by
  constructor
  · intro x hx
    have h : x - 2 ≠ 0 := sub_ne_zero.2 hx
    have e1 : (5 * x + 1) / (x - 2) - 5 = 11 / (x - 2) := by
      field_simp
      try ring
    have e2 : 2 * ((5 * x + 1) / (x - 2)) + 1 = (11 * x) / (x - 2) := by
      field_simp
      try ring
    rw [e1, e2]
    field_simp
  · intro y hy
    have h : y - 5 ≠ 0 := sub_ne_zero.2 hy
    have e1 : (2 * y + 1) / (y - 5) - 2 = 11 / (y - 5) := by
      field_simp
      try ring
    have e2 : 5 * ((2 * y + 1) / (y - 5)) + 1 = (11 * y) / (y - 5) := by
      field_simp
      try ring
    rw [e1, e2]
    field_simp
