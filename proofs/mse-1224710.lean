import OMAStatements.S_mse_1224710
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1224710.main := by
  intro x y h
  constructor
  · intro hx
    exact h (dvd_mul_of_dvd_left hx y)
  · intro hy
    exact h (dvd_mul_of_dvd_right hy x)
