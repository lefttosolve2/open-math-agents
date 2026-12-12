import OMAStatements.S_mse_474514
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_474514.main := by
  intro r
  have h : (Nat.factorial r : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero r
  rw [Nat.factorial_succ]
  push_cast
  field_simp
  ring
