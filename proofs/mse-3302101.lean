import OMAStatements.S_mse_3302101
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3302101.main := by
  intro x y h1 h2
  have hy : y = 5 - x := by linarith
  subst hy
  have h3 : (x - 2) * (x - 3) = 0 := by nlinarith
  rcases mul_eq_zero.mp h3 with h | h
  · left; constructor <;> linarith
  · right; constructor <;> linarith
