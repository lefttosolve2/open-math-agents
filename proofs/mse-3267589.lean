import OMAStatements.S_mse_3267589
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3267589.main := by
  intro t
  have h2 : Real.cos (2 * t) = 2 * Real.cos t ^ 2 - 1 := Real.cos_two_mul t
  have h4 : Real.cos (4 * t) = 2 * Real.cos (2 * t) ^ 2 - 1 := by
    rw [show 4 * t = 2 * (2 * t) by ring]
    exact Real.cos_two_mul (2 * t)
  rw [h4, h2]
  nlinarith [sq_nonneg (Real.cos t ^ 2 - 1)]
