import OMAStatements.S_mse_258332
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_258332.main := by
  intro p z
  rw [Polynomial.aeval_conj]
  simp
