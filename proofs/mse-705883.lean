import OMAStatements.S_mse_705883
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_705883.main := by
  intro a b ha hab
  have hb : 0 < b := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [Real.lt_sqrt ha.le]
    nlinarith [mul_lt_mul_of_pos_left hab ha]
  · rw [Real.sqrt_lt' hb]
    nlinarith [mul_lt_mul_of_pos_right hab hb]
  · have h2 : (0 : ℝ) ≤ (a + b) / 2 := by linarith
    calc Real.sqrt (a * b) ≤ Real.sqrt (((a + b) / 2) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (a - b)])
      _ = (a + b) / 2 := Real.sqrt_sq h2
