import OMAStatements.S_mse_1293773
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1293773.main := by
  intro f L a ha h
  have hc : Filter.Tendsto (fun x : ℝ => a * x) (nhds 0) (nhds (a * 0)) := (by fun_prop : Continuous fun x : ℝ => a * x).tendsto 0
  rw [mul_zero] at hc
  exact h.comp hc
