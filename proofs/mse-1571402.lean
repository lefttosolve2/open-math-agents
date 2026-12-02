import OMAStatements.S_mse_1571402
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1571402.main := by
  intro n
  have h : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases h with h | h | h | h <;> simp [pow_two, Int.mul_emod, h]
