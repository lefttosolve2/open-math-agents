import OMAStatements.S_mse_403210
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_403210.main := by
  have h := (Real.continuous_sin.tendsto 0).comp tendsto_one_div_atTop_nhds_zero_nat
  rw [Real.sin_zero] at h
  exact h
