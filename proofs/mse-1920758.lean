import OMAStatements.S_mse_1920758
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1920758.main := by
  intro x hx
  have h := Real.add_one_le_exp ((x - 2) / 2)
  have hE : Real.exp ((x - 2) / 2) ^ 2 = Real.exp (x - 2) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have h2 : x / 2 ≤ Real.exp ((x - 2) / 2) := by linarith
  rw [← hE]
  nlinarith [mul_le_mul h2 h2 (by linarith) (Real.exp_pos _).le]
