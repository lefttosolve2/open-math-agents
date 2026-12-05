import OMAStatements.S_mse_270344
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_270344.main := by
  intro a b c h
  rw [discrim] at h
  have h2 : (b + c - 2 * a) ^ 2 = 0 := by linear_combination h
  have h3 := (pow_eq_zero_iff two_ne_zero).mp h2
  linarith
