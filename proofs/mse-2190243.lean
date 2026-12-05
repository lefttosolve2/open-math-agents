import OMAStatements.S_mse_2190243
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2190243.main := by
  rintro ⟨x, y, h⟩
  have key : x ^ 2 % 3 = 0 ∨ x ^ 2 % 3 = 1 := by
    rcases (by omega : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2) with h | h | h <;>
      simp [pow_two, Int.mul_emod, h]
  omega
