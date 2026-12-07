import OMAStatements.S_mse_1242530
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1242530.main := by
  have hc : Continuous (fun x : ℝ => (3 * x ^ 2 - 3) * Real.sin x) := by fun_prop
  have h := hc.tendsto (-1)
  simpa using h
