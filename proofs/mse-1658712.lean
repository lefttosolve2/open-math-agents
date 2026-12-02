import OMAStatements.S_mse_1658712
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1658712.main := by
  intro a h
  have h2 : Filter.Tendsto (fun n => Real.sqrt (a n)) Filter.atTop (nhds (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp h
  rwa [Real.sqrt_zero] at h2
