import OMAStatements.S_mse_1453118
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1453118.main := by
  rintro ⟨x, y, h⟩
  have h1 : x ^ 2 % 3 = 0 ∨ x ^ 2 % 3 = 1 := by
    have : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
    rcases this with h | h | h <;> simp [pow_two, Int.mul_emod, h]
  omega
