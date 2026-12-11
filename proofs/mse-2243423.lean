import OMAStatements.S_mse_2243423
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2243423.main := by
  intro n A B h1 h2
  have e1 : B * (B - A) = 1 := by
    rw [mul_sub, ← sq, h1]
    abel
  have e2 : (B - A) * B = 1 := mul_eq_one_comm.mp e1
  have e3 : A * (B - A) = 0 := by
    rw [mul_sub, ← sq, h2, sub_self]
  calc A = A * ((B - A) * B) := by rw [e2, mul_one]
    _ = A * (B - A) * B := by rw [mul_assoc]
    _ = 0 := by rw [e3, zero_mul]
