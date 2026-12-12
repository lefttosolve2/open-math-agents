import OMAStatements.S_mse_3582579
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3582579.main := by
  intro a b c h1 h2
  have hu : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hv : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have h15 : Real.log 15 = Real.log 3 + Real.log 5 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have e1 := congrArg Real.log h1
  have e2 := congrArg Real.log h2
  rw [Real.log_rpow (by norm_num), Real.log_rpow (by norm_num)] at e1
  rw [Real.log_rpow (by norm_num), Real.log_rpow (by norm_num), h15] at e2
  generalize Real.log 3 = u at *
  generalize Real.log 5 = v at *
  have huv : 0 < u + v := by linarith
  have ha : a = b * v / (3 * u) := by
    field_simp
    linarith
  have hc : c = 5 * b * v / (3 * (u + v)) := by
    field_simp
    linarith
  rw [ha, hc]
  field_simp
  ring
