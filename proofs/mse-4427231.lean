import OMAStatements.S_mse_4427231
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4427231.main := by
  intro S
  exact (Metric.lipschitz_infDist_pt S).uniformContinuous
