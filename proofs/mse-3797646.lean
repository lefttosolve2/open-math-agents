import OMAStatements.S_mse_3797646
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3797646.main := by
  intro x
  have hs : Real.sqrt 41 ^ 2 = 41 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 41 := Real.sqrt_nonneg _
  have hs6 : 6 < Real.sqrt 41 := by nlinarith
  have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
  rw [Real.lt_sqrt (by positivity)]
  constructor
  · intro h
    by_contra hc
    push_neg at hc
    nlinarith [mul_nonneg (sub_nonneg.2 hc) (by linarith : (0 : ℝ) ≤ x ^ 2 - (-3 - Real.sqrt 41) / 2)]
  · intro h
    nlinarith [mul_pos (by linarith : (0 : ℝ) < (-3 + Real.sqrt 41) / 2 - x ^ 2) (by linarith : (0 : ℝ) < x ^ 2 - (-3 - Real.sqrt 41) / 2)]
