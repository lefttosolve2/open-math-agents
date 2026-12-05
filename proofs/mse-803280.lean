import OMAStatements.S_mse_803280
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_803280.main := by
  have hc : Continuous (fun x : ℝ => x ^ 2 - 1) := by fun_prop
  have h := hc.tendsto 0
  norm_num at h
  exact h
