import OMAStatements.S_mse_2449538
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2449538.main := by
  rintro n hn ⟨x, y, h⟩
  have key : ∀ z : ℤ, z ^ 3 % 7 = 0 ∨ z ^ 3 % 7 = 1 ∨ z ^ 3 % 7 = 6 := by
    intro z
    rcases (by omega : z % 7 = 0 ∨ z % 7 = 1 ∨ z % 7 = 2 ∨ z % 7 = 3 ∨ z % 7 = 4 ∨ z % 7 = 5 ∨ z % 7 = 6)
      with h | h | h | h | h | h | h <;> simp [pow_succ, Int.mul_emod, h]
  unfold Int.ModEq at hn
  have kx := key x
  have ky := key y
  omega
