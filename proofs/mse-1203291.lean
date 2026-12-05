import OMAStatements.S_mse_1203291
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1203291.main := by
  intro x y hx hy
  exact le_trans (le_abs_self _) (Real.abs_le_sqrt (by nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy, sq_nonneg (Real.sqrt x - Real.sqrt y)]))
