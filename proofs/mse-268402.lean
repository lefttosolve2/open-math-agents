import OMAStatements.S_mse_268402
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_268402.main := by
  rintro n ⟨k, hk⟩
  have h : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by omega
  rcases h with h | h | h | h <;> simp [pow_two, Int.mul_emod, h]
