import OMAStatements.S_mo_1265
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_1265.main := by
  rintro k hk ⟨m, hm⟩
  have h1 : (2 * k + 1) ^ 2 < m ^ 2 := by
    rw [← hm]
    nlinarith
  have h2 : m ^ 2 < (2 * k + 2) ^ 2 := by
    rw [← hm]
    nlinarith
  have h3 : 2 * k + 1 < m := lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) h1
  have h4 : m < 2 * k + 2 := lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) h2
  omega
