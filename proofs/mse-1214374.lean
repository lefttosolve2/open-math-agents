import OMAStatements.S_mse_1214374
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1214374.main := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpi : (2 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
  have hlt : Real.log 2 < Real.log Real.pi := Real.log_lt_log (by norm_num) hpi
  have h3 : 0 < Real.log Real.pi := h2.trans hlt
  have h2' : Real.log 2 ≠ 0 := h2.ne'
  have h3' : Real.log Real.pi ≠ 0 := h3.ne'
  simp only [Real.logb, one_div_div]
  have e : Real.log Real.pi / Real.log 2 + Real.log 2 / Real.log Real.pi - 2 = (Real.log Real.pi - Real.log 2) ^ 2 / (Real.log 2 * Real.log Real.pi) := by
    first | (field_simp; ring) | field_simp
  have hp : 0 < (Real.log Real.pi - Real.log 2) ^ 2 / (Real.log 2 * Real.log Real.pi) := by
    apply div_pos
    · exact pow_pos (sub_pos.mpr hlt) 2
    · positivity
  linarith
