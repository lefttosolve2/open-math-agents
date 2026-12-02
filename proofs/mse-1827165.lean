import OMAStatements.S_mse_1827165
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1827165.main := by
  rintro n ⟨k, hk⟩
  have h : n % 16 = 1 ∨ n % 16 = 3 ∨ n % 16 = 5 ∨ n % 16 = 7 ∨ n % 16 = 9 ∨ n % 16 = 11 ∨ n % 16 = 13 ∨ n % 16 = 15 := by omega
  rcases h with h | h | h | h | h | h | h | h <;> simp [pow_succ, Int.mul_emod, h]
