import OMAStatements.S_mse_1779458
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1779458.main := by
  intro a b h
  have h' : Real.sqrt (a ^ 2 + 1) - a = Real.sqrt (b ^ 2 + 1) - b := h
  have sa := Real.sq_sqrt (show (0 : ℝ) ≤ a ^ 2 + 1 by positivity)
  have sb := Real.sq_sqrt (show (0 : ℝ) ≤ b ^ 2 + 1 by positivity)
  have ka : 2 * (Real.sqrt (a ^ 2 + 1) - a) * a + (Real.sqrt (a ^ 2 + 1) - a) ^ 2 = 1 := by linear_combination sa
  have kb : 2 * (Real.sqrt (b ^ 2 + 1) - b) * b + (Real.sqrt (b ^ 2 + 1) - b) ^ 2 = 1 := by linear_combination sb
  rw [h'] at ka
  generalize hY : Real.sqrt (b ^ 2 + 1) - b = Y at ka kb
  rcases eq_or_ne Y 0 with h0 | h0
  · rw [h0] at ka
    norm_num at ka
  · have hm : Y * (a - b) = 0 := by nlinarith [ka, kb]
    rcases mul_eq_zero.mp hm with h1 | h1
    · exact absurd h1 h0
    · linarith
