import OMAStatements.S_mse_952872
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_952872.main := by
  have hD : (1.732 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hC : (1.9318 : ℝ) < Real.sqrt (2 + Real.sqrt 3) := by
    rw [Real.lt_sqrt (by norm_num)]
    nlinarith
  have hB : (1.98287 : ℝ) < Real.sqrt (2 + Real.sqrt (2 + Real.sqrt 3)) := by
    rw [Real.lt_sqrt (by norm_num)]
    nlinarith
  have hA : Real.sqrt (2 - Real.sqrt (2 + Real.sqrt (2 + Real.sqrt 3))) < 0.13089 := by
    rw [Real.sqrt_lt' (by norm_num)]
    nlinarith
  have hpi := Real.pi_gt_d4
  linarith
