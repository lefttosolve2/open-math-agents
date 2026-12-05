import OMAStatements.S_mse_334363
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_334363.main := by
  intro x h
  simpa [one_div] using h.inv₀ (by norm_num : (2 : ℝ) ≠ 0)
