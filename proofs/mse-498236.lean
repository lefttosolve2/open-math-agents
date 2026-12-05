import OMAStatements.S_mse_498236
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_498236.main := by
  rintro ⟨x, y, h⟩
  have e : x ^ 2 + x * y - y ^ 2 = (x + 3 * y) ^ 2 - 5 * (x * y + 2 * y ^ 2) := by ring
  rw [e] at h
  have key : ∀ z : ℤ, z ^ 2 % 5 = 0 ∨ z ^ 2 % 5 = 1 ∨ z ^ 2 % 5 = 4 := by
    intro z
    rcases (by omega : z % 5 = 0 ∨ z % 5 = 1 ∨ z % 5 = 2 ∨ z % 5 = 3 ∨ z % 5 = 4)
      with h | h | h | h | h <;> simp [pow_two, Int.mul_emod, h]
  have := key (x + 3 * y)
  omega
