import OMAStatements.S_mse_871353
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_871353.main := by
  intro n h
  have h' : n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  rcases h' with h' | h' | h' | h' <;> simp [pow_succ, Int.mul_emod, h']
