import OMAStatements.S_mse_4358772
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4358772.main := by
  intro x y hd h
  have h1 := abs_nonneg (3 * x - 2 * y - 11)
  have h2 := Real.sqrt_nonneg (31 - 8 * x + 5 * y)
  have e1 : |3 * x - 2 * y - 11| = 0 := by linarith
  have e2 : Real.sqrt (31 - 8 * x + 5 * y) = 0 := by linarith
  have e3 := abs_eq_zero.mp e1
  have e4 := (Real.sqrt_eq_zero hd).mp e2
  constructor <;> linarith
