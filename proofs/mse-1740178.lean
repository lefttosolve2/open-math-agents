import OMAStatements.S_mse_1740178
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1740178.main := by
  rintro ⟨x, y, h⟩
  have key : y ^ 2 % 3 = 0 ∨ y ^ 2 % 3 = 1 := by
    rcases (by omega : y % 3 = 0 ∨ y % 3 = 1 ∨ y % 3 = 2) with h | h | h <;>
      simp [pow_two, Int.mul_emod, h]
  omega
