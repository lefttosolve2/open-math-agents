import OMAStatements.S_mse_571936
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_571936.main := by
  intro n
  have h : n % 8 = 0 ∨ n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 4 ∨ n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7 := by omega
  rcases h with h | h | h | h | h | h | h | h <;> simp [pow_succ, Int.mul_emod, h]
