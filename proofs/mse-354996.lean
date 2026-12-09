import OMAStatements.S_mse_354996
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_354996.main := by
  intro x
  have ht : (0 : ℝ) ≤ x ^ 2 := sq_nonneg x
  have hb := one_add_mul_le_pow (a := x ^ 2 - 1) (by linarith) 1008
  have he : (1 + (x ^ 2 - 1)) ^ 1008 = x ^ 2016 := by ring
  rw [he] at hb
  push_cast at hb
  linarith
