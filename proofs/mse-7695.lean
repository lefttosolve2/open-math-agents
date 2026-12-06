import OMAStatements.S_mse_7695
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_7695.main := by
  have h := Real.cos_pi_div_five
  have e : 2 * Real.pi / 5 = 2 * (Real.pi / 5) := by ring
  rw [e, Real.cos_two_mul, h]
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith
