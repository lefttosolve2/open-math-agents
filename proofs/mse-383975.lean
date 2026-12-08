import OMAStatements.S_mse_383975
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_383975.main := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h0 := Real.sqrt_nonneg 3
  have h1 : 1 ≤ Real.sqrt 3 := by nlinarith
  rw [show 4 + 2 * Real.sqrt 3 = (1 + Real.sqrt 3) ^ 2 by linear_combination -h3,
    show 4 - 2 * Real.sqrt 3 = (Real.sqrt 3 - 1) ^ 2 by linear_combination -h3,
    Real.sqrt_sq (by positivity), Real.sqrt_sq (by linarith)]
  ring
