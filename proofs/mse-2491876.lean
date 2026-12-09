import OMAStatements.S_mse_2491876
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2491876.main := by
  intro h
  have hc : Continuous (fun x : ℝ => 2 * x + 1) := by fun_prop
  have h2 : Filter.Tendsto (fun x : ℝ => 2 * x + 1) (nhdsWithin 1 {1}ᶜ) (nhds (2 * 1 + 1)) :=
    (hc.tendsto 1).mono_left nhdsWithin_le_nhds
  have h3 := tendsto_nhds_unique h h2
  norm_num at h3
