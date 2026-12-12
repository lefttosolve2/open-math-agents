import OMAStatements.S_mse_1894378
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1894378.main := by
  intro S
  exact Metric.continuous_infDist_pt S
