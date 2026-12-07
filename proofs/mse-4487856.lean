import OMAStatements.S_mse_4487856
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4487856.main := by
  intro R _ u v h1 h2
  have h3 : u * (v * u - 1 + v) = 1 := by
    rw [mul_add, mul_sub, ← mul_assoc, h1, one_mul, mul_one, sub_self, zero_add]
  have h4 := h2 _ h3
  calc v * u = (v * u - 1 + v) - v + 1 := by abel
    _ = 1 := by rw [h4]; abel
