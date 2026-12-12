import OMAStatements.S_mse_71041
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_71041.main := by
  intro a b c d e
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    have hsum : (a - 3) ^ 2 + (b - 2) ^ 2 + (c - 1) ^ 2 + (d - 5) ^ 2 + (e - 4) ^ 2 = 0 := by
      linear_combination h1 + h2 + h3 + h4 + h5
    have q1 := sq_nonneg (a - 3)
    have q2 := sq_nonneg (b - 2)
    have q3 := sq_nonneg (c - 1)
    have q4 := sq_nonneg (d - 5)
    have q5 := sq_nonneg (e - 4)
    have z1 : (a - 3) ^ 2 = 0 := by linarith
    have z2 : (b - 2) ^ 2 = 0 := by linarith
    have z3 : (c - 1) ^ 2 = 0 := by linarith
    have z4 : (d - 5) ^ 2 = 0 := by linarith
    have z5 : (e - 4) ^ 2 = 0 := by linarith
    have y1 := (pow_eq_zero_iff two_ne_zero).mp z1
    have y2 := (pow_eq_zero_iff two_ne_zero).mp z2
    have y3 := (pow_eq_zero_iff two_ne_zero).mp z3
    have y4 := (pow_eq_zero_iff two_ne_zero).mp z4
    have y5 := (pow_eq_zero_iff two_ne_zero).mp z5
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, rfl, rfl, rfl⟩
    norm_num
