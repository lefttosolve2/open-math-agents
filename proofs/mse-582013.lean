import OMAStatements.S_mse_582013
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_582013.main := by
  first
    | exact Real.measurable_exp
    | exact Real.continuous_exp.measurable
