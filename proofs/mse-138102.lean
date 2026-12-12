import OMAStatements.S_mse_138102
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_138102.main := by
  intro x y z h1 h3 h5
  have hz : z = -x - y := by linear_combination h1
  subst hz
  linear_combination (-1 / 15 : ℂ) * h5 + ((x ^ 2 + x * y + y ^ 2) / 9) * h3
