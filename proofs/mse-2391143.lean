import OMAStatements.S_mse_2391143
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2391143.main := by
  intro x y z
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hs : (x - 1) ^ 2 + (y - 1) ^ 2 + (z - 1) ^ 2 = 0 := by linear_combination h1 + h2 + h3
    have nx := sq_nonneg (x - 1)
    have ny := sq_nonneg (y - 1)
    have nz := sq_nonneg (z - 1)
    have ex : x - 1 = 0 := (pow_eq_zero_iff two_ne_zero).mp (by linarith)
    have ey : y - 1 = 0 := (pow_eq_zero_iff two_ne_zero).mp (by linarith)
    have ez : z - 1 = 0 := (pow_eq_zero_iff two_ne_zero).mp (by linarith)
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, rfl⟩
    norm_num
