import OMAStatements.S_mse_307374
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_307374.main := by
  intro G _ x h
  have hx2 : x * x = 1 := by
    have := h 1
    rw [mul_one, one_pow] at this
    exact this
  refine ⟨by rw [sq]; exact hx2, ?_⟩
  intro y
  have hy : y = y ^ 9 := by
    calc y = x * (x * y * x) * x := by
          rw [show x * (x * y * x) * x = (x * x) * y * (x * x) by simp only [mul_assoc], hx2, one_mul, mul_one]
      _ = x * y ^ 3 * x := by rw [h y]
      _ = (y ^ 3) ^ 3 := h (y ^ 3)
      _ = y ^ 9 := by rw [← pow_mul]
  have e : y ^ 8 * y = 1 * y := by
    rw [one_mul, ← pow_succ]
    exact hy.symm
  exact mul_right_cancel e
