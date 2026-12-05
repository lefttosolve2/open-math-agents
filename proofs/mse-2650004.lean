import OMAStatements.S_mse_2650004
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2650004.main := by
  intro α R h x y z hxy hyz
  have e := h x y hxy
  subst e
  exact hyz
