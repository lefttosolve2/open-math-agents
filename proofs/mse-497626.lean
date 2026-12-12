import OMAStatements.S_mse_497626
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_497626.main := by
  intro n x y hx hy
  have h1 : x ^ 2 % 7 = 0 ∨ x ^ 2 % 7 = 1 ∨ x ^ 2 % 7 = 2 ∨ x ^ 2 % 7 = 4 := by
    have : x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4 ∨ x % 7 = 5 ∨ x % 7 = 6 := by omega
    rcases this with h | h | h | h | h | h | h <;> simp [pow_two, Int.mul_emod, h]
  have h2 : y ^ 3 % 7 = 0 ∨ y ^ 3 % 7 = 1 ∨ y ^ 3 % 7 = 6 := by
    have : y % 7 = 0 ∨ y % 7 = 1 ∨ y % 7 = 2 ∨ y % 7 = 3 ∨ y % 7 = 4 ∨ y % 7 = 5 ∨ y % 7 = 6 := by omega
    rcases this with h | h | h | h | h | h | h <;> simp [pow_succ, Int.mul_emod, h]
  omega
