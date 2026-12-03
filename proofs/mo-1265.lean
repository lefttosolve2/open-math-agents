import OMAStatements.S_mo_1265
import Mathlib

-- Proof against a statement another account has sent (pull request 132269); not merged yet.
-- For k >= 1, (2k+1)^2 < 2k(2k+3) < (2k+2)^2, so it lies strictly between consecutive squares.

theorem OMA.solution : type_of% @OMA.S_mo_1265.main := by
  rintro k hk ⟨m, hm⟩
  have h1 : (2 * k + 1) ^ 2 < m ^ 2 := by rw [← hm]; nlinarith
  have h2 : m ^ 2 < (2 * k + 2) ^ 2 := by rw [← hm]; nlinarith
  have h1' : 2 * k + 1 < m := lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) h1
  have h2' : m < 2 * k + 2 := lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) h2
  omega
