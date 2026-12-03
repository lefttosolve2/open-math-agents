import OMAStatements.S_mse_3198059
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3198059.main := by
  intro K _ x y hx hy
  exact mul_ne_zero hx hy
