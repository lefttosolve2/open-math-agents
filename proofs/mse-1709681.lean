import OMAStatements.S_mse_1709681
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1709681.main := by
  intro x hx
  rw [le_div_iff₀ (by linarith)]
  have h := Real.add_one_le_exp (-x)
  have he : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add]
    simp
  nlinarith [mul_le_mul_of_nonneg_left h (Real.exp_pos x).le]
