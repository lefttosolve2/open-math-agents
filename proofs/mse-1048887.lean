import OMAStatements.S_mse_1048887
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1048887.main := by
  intro F _ f g h
  exact Polynomial.eq_of_infinite_eval_eq f g h
