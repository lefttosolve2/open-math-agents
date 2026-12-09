import OMAStatements.S_mse_2228975
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2228975.main := by
  intro k
  have hD : Real.sqrt ((2 + k) ^ 2 + 12) ^ 2 = (2 + k) ^ 2 + 12 := Real.sq_sqrt (by positivity)
  have h0 := Real.sqrt_nonneg ((2 + k) ^ 2 + 12)
  have h1 : 2 + k < Real.sqrt ((2 + k) ^ 2 + 12) := by nlinarith
  have h2 : -(2 + k) < Real.sqrt ((2 + k) ^ 2 + 12) := by nlinarith
  refine ⟨((2 + k) - Real.sqrt ((2 + k) ^ 2 + 12)) / 2, ((2 + k) + Real.sqrt ((2 + k) ^ 2 + 12)) / 2, by linarith, by linarith, ?_⟩
  intro x
  have key : x ^ 2 - (2 + k) * x - 3 = (x - ((2 + k) - Real.sqrt ((2 + k) ^ 2 + 12)) / 2) * (x - ((2 + k) + Real.sqrt ((2 + k) ^ 2 + 12)) / 2) := by
    linear_combination (1 / 4 : ℝ) * hD
  rw [key, mul_eq_zero, sub_eq_zero, sub_eq_zero]
