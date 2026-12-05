import OMAStatements.S_mse_4181890
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4181890.main := by
  intro x h
  have e := congrArg Real.log h
  rw [Real.log_rpow (by norm_num), Real.log_rpow (by norm_num)] at e
  have h5 : Real.log (1 / 5) = - Real.log 5 := by rw [one_div, Real.log_inv]
  have h10 : Real.log 10 = Real.log 2 + Real.log 5 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [h5] at e
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
  simp only [Real.logb]
  rw [h10]
  generalize Real.log 2 = u at *
  generalize Real.log 5 = v at *
  have huv : 0 < u + v := by linarith
  rw [eq_div_iff (by positivity)]
  field_simp
  nlinarith [e]
