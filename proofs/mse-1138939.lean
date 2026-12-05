import OMAStatements.S_mse_1138939
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1138939.main := by
  intro n hn
  have h : (3 : ℤ) ≤ n := by exact_mod_cast hn
  nlinarith
