import OMAStatements.S_mse_2039
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2039.main := by
  intro x y z hx hy hz h
  have hz' : z = -x - y := by linarith
  subst hz'
  field_simp
  ring
