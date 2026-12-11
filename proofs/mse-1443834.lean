import OMAStatements.S_mse_1443834
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1443834.main := by
  intro a b y h hy
  exact Int.sq_of_gcd_eq_one h hy
