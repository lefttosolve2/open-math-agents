import OMAStatements.S_mse_1056797
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1056797.main := by
  intro x hx
  exact Real.sqrt_pos.mpr hx
