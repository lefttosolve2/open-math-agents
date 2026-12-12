import OMAStatements.S_mse_1126345
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1126345.main := by
  intro a b c ha hb hc h1 h5
  have hid : ((a - b) * (b - c) * (c - a)) ^ 2 = (a + b + c) ^ 2 * (a * b + b * c + c * a) ^ 2 - 4 * (a * b + b * c + c * a) ^ 3 - 4 * (a + b + c) ^ 3 * (a * b * c) + 18 * (a + b + c) * (a * b + b * c + c * a) * (a * b * c) - 27 * (a * b * c) ^ 2 := by ring
  rw [h1, h5] at hid
  have hD : 0 ≤ -(4 * (a + b + c) - 17) * ((a + b + c) ^ 2 - 2 * (a + b + c) - 31) := by nlinarith [sq_nonneg ((a - b) * (b - c) * (c - a))]
  have hpos : 0 < a + b + c := by linarith
  have hp3 : 3 < a + b + c := by nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
  have hs : Real.sqrt 32 ^ 2 = 32 := Real.sq_sqrt (by norm_num)
  have hs5 : 5 < Real.sqrt 32 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  constructor
  · by_contra hlt
    push_neg at hlt
    have hq : (a + b + c - 1) ^ 2 < 32 := by nlinarith
    nlinarith [mul_pos (by linarith : (0:ℝ) < 17 - 4 * (a + b + c)) (by linarith : (0:ℝ) < 32 - (a + b + c - 1) ^ 2)]
  · by_contra hgt
    push_neg at hgt
    have e1 : 0 < a + b + c - 1 - Real.sqrt 32 := by linarith
    have e2 : 0 < a + b + c - 1 + Real.sqrt 32 := by linarith
    have e3 : 0 < 4 * (a + b + c) - 17 := by linarith
    have e12 : 0 < (a + b + c - 1) ^ 2 - 32 := by nlinarith [mul_pos e1 e2]
    nlinarith [mul_pos e12 e3]
