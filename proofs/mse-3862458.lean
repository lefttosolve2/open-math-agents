import OMAStatements.S_mse_3862458
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3862458.main := by
  intro k
  have h1 : ((k : ℚ) + 1) ≠ 0 := by positivity
  have h2 : ((k : ℚ) + 2) ≠ 0 := by positivity
  field_simp
  ring
