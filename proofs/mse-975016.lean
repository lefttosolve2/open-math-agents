import OMAStatements.S_mse_975016
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_975016.main := by
  intro x
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  constructor
  · intro h
    have h' : (x - (-1 / 2 + Real.sqrt 2)) * (x - (-1 / 2 - Real.sqrt 2)) = 0 := by nlinarith [hs]
    rcases mul_eq_zero.mp h' with h1 | h1
    · left; linarith
    · right; linarith
  · rintro (rfl | rfl) <;> nlinarith [hs]
