import OMAStatements.S_mse_1219291
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1219291.main := by
  intro a b
  rcases le_total a b with h | h
  · rw [max_eq_right h, abs_of_nonpos (by linarith)]
    ring
  · rw [max_eq_left h, abs_of_nonneg (by linarith)]
    ring
