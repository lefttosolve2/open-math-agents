import OMAStatements.S_mse_2090027
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2090027.main := by
  intro x
  by_cases h : x - 1 / 2 < 0
  · have := Real.sqrt_nonneg (x ^ 2 - x + 1)
    linarith
  · push_neg at h
    have hlt : x - 1 / 2 < Real.sqrt (x ^ 2 - x + 1) := by
      rw [Real.lt_sqrt h]
      nlinarith
    linarith
