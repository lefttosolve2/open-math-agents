import OMAStatements.S_mse_3238575
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3238575.main := by
  intro x
  have key : (x + 2) * (x - 3) * (x - 1) + 4 = (x - 2) * (x ^ 2 - 5) := by ring
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [key]
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h1 | h1
    · left
      linarith
    · right
      have h2 : (x - Real.sqrt 5) * (x + Real.sqrt 5) = 0 := by nlinarith
      rcases mul_eq_zero.mp h2 with h3 | h3
      · left
        linarith
      · right
        linarith
  · rintro (h | h | h)
    · rw [h]
      ring
    · rw [h, h5]
      ring
    · rw [h, neg_sq, h5]
      ring
