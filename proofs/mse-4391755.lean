import OMAStatements.S_mse_4391755
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4391755.main := by
  intro F hF h1 h4
  have e2 := hF 2
  have e3 := hF 3
  have e4 := hF 4
  have e5 := hF 5
  have e6 := hF 6
  have e7 := hF 7
  have e8 := hF 8
  have e9 := hF 9
  norm_num at e2 e3 e4 e5 e6 e7 e8 e9
  linarith
