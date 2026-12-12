import OMAStatements.S_mse_310528
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_310528.main := by
  intro m
  have h : {x : EuclideanSpace ℝ (Fin m) | ‖x‖ = 1} = Metric.sphere 0 1 := by
    ext x
    simp
  rw [h]
  exact isCompact_sphere 0 1
