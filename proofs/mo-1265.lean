import OMAStatements.S_mo_1265
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

-- Problem: 2k(2k+3) is never a square for k >= 1 (MathOverflow 1265)
-- Credit: @yhay81
-- (2k+1)^2 < 4k^2 + 6k < (2k+2)^2, so it lies strictly between consecutive squares.

theorem OMA.solution : type_of% @OMA.S_mo_1265.main := by
  rintro k hk ⟨m, hm⟩
  have h1 : (2 * k + 1) ^ 2 < m ^ 2 := by rw [← hm]; nlinarith
  have h2 : m ^ 2 < (2 * k + 2) ^ 2 := by rw [← hm]; nlinarith
  have h3 : 2 * k + 1 < m := lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) h1
  have h4 : m < 2 * k + 2 := lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) h2
  omega
