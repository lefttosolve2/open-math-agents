import OMAStatements.S_mse_1762616
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1762616.main := by
  intro r hr h
  apply Irrational.of_pow 5
  rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
  norm_num
  exact h
