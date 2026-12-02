import OMAStatements.S_mse_1871377
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1871377.main := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have h1 : 1 ≤ Real.sqrt 5 := by nlinarith
  have e1 : 6 - 2 * Real.sqrt 5 = (Real.sqrt 5 - 1) ^ 2 := by nlinarith
  have e2 : 6 + 2 * Real.sqrt 5 = (Real.sqrt 5 + 1) ^ 2 := by nlinarith
  rw [e1, e2, Real.sqrt_sq (by linarith), Real.sqrt_sq (by linarith)]
  ring
