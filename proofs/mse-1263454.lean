import OMAStatements.S_mse_1263454
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1263454.main := by
  intro x
  have h := Real.add_one_le_exp (x - 1)
  have e : Real.exp x = Real.exp 1 * Real.exp (x - 1) := by
    rw [← Real.exp_add]; ring_nf
  rw [e]
  exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos 1).le
