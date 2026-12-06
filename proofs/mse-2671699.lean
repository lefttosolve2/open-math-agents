import OMAStatements.S_mse_2671699
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2671699.main := by
  intro a ha
  have h2 : 0 < a + 2 := by nlinarith
  rw [div_pow, div_lt_iff₀ (by positivity)]
  nlinarith
