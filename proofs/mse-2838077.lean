import OMAStatements.S_mse_2838077
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2838077.main := by
  intro x y
  constructor
  · intro h
    have h2 : (x - y) * (x - 3 * y) = 0 := by linear_combination h
    rcases mul_eq_zero.mp h2 with h3 | h3
    · left
      linarith
    · right
      linarith
  · rintro (h | h)
    · rw [h]
      ring
    · rw [h]
      ring
