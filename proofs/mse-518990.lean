import OMAStatements.S_mse_518990
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_518990.main := by
  intro a b c hc hcb hb ha h
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hs1 : 1 < Real.sqrt 2 := by nlinarith
  by_contra hne
  push_neg at hne
  have hpos : 0 < 1 + Real.sqrt 2 - b := by linarith
  have hlt : 1 + Real.sqrt 2 - b < a := by linarith
  have hsq : (1 + Real.sqrt 2 - b) ^ 2 < a ^ 2 := by nlinarith
  have hcs : 0 < c ^ 2 := by positivity
  nlinarith [mul_nonneg (sub_nonneg.mpr hb) (by linarith : (0 : ℝ) ≤ Real.sqrt 2 - b), hs, hsq, hcs, h]
