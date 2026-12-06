import OMAStatements.S_mse_1150679
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1150679.main := by
  intro G _ x a h n
  have hax : a * x = x⁻¹ := eq_inv_of_mul_eq_one_right (by rw [← mul_assoc]; exact h)
  have h2 : (x * a) ^ 2 = a := by
    rw [sq, mul_assoc, ← mul_assoc a x a, hax, ← mul_assoc, mul_inv_cancel, one_mul]
  rw [show 2 * n + 2 = 2 * (n + 1) by ring, pow_mul, h2]
