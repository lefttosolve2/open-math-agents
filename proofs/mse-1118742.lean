import OMAStatements.S_mse_1118742
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1118742.main := by
  intro x y h
  have hx := Real.sq_sqrt (show (0 : ℝ) ≤ x ^ 2 + 1 by positivity)
  have hy := Real.sq_sqrt (show (0 : ℝ) ≤ y ^ 2 + 1 by positivity)
  have hA : (x + Real.sqrt (x ^ 2 + 1)) * (Real.sqrt (x ^ 2 + 1) - x) = 1 := by linear_combination hx
  have hB : (y + Real.sqrt (y ^ 2 + 1)) * (Real.sqrt (y ^ 2 + 1) - y) = 1 := by linear_combination hy
  have hA0 : x + Real.sqrt (x ^ 2 + 1) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hA
    exact zero_ne_one hA
  have hB0 : y + Real.sqrt (y ^ 2 + 1) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hB
    exact zero_ne_one hB
  have e1 : y + Real.sqrt (y ^ 2 + 1) = Real.sqrt (x ^ 2 + 1) - x := mul_left_cancel₀ hA0 (h.trans hA.symm)
  have h' : (y + Real.sqrt (y ^ 2 + 1)) * (x + Real.sqrt (x ^ 2 + 1)) = 1 := by
    rw [mul_comm]
    exact h
  have e2 : x + Real.sqrt (x ^ 2 + 1) = Real.sqrt (y ^ 2 + 1) - y := mul_left_cancel₀ hB0 (h'.trans hB.symm)
  linarith
