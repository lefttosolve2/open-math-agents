import OMAStatements.S_mse_5937
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_5937.main := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h5l : Real.sqrt 5 < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have h6l : Real.sqrt 6 < 5 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have e1 : 4 / (3 - Real.sqrt 5) = 3 + Real.sqrt 5 := by
    rw [div_eq_iff (by linarith)]
    nlinarith
  have e2 : (6 - 5 * Real.sqrt 6) / (5 - Real.sqrt 6) = -Real.sqrt 6 := by
    rw [div_eq_iff (by linarith)]
    nlinarith
  have e3 : Real.sqrt (61 + 24 * Real.sqrt 5) = 4 + 3 * Real.sqrt 5 := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    nlinarith
  rw [e1, e2, e3]
  nlinarith
