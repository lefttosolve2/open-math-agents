import OMAStatements.S_mse_1653889
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1653889.main := by
  intro a b ha hb hab
  calc b ^ b < b ^ a := Real.rpow_lt_rpow_of_exponent_lt hb hab
    _ < a ^ a := Real.rpow_lt_rpow (by linarith) hab (by linarith)
