import OMAStatements.S_mse_913954
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_913954.main := by
  intro h
  have h1 : Real.sqrt (-1) = 0 := Real.sqrt_eq_zero_of_nonpos (by norm_num)
  have := h (-1) (-1)
  rw [h1] at this
  norm_num at this
